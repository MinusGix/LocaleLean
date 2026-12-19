/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/

import LocaleLean.Integration.Product
import LocaleLean.Integration.SmallCells

/-! # Joint finite observations

Ask both questions at the same time. Increasing finite observations
that generate their respective spaces generate the σ-frame tensor.
Only one coordinate needs to admit partitions of arbitrarily small
mass for the joint space to have them.
-/

open SigmaFrame SigmaFrame.Tensor SigmaValuation SigmaCompleteLattice
namespace LocaleLean.Integration
noncomputable section
universe u
variable {X Y : Type u} [SigmaFrame X] [SigmaFrame Y] [DecidableEq X] [DecidableEq Y]
  {μ : SigmaValuation X} {ν : SigmaValuation Y}

private theorem rectangle_mono {a c : X} {b d : Y} (h : a ≤ c) (k : b ≤ d) :
    tmul a b ≤ tmul c d := by
  rw [tmul_def, tmul_def]
  exact inf_le_inf (inl.monotone h) (inr.monotone k)

namespace Observation

private theorem product_cover (P : Observation μ) (Q : Observation ν) :
    (Finset.univ.sup fun i : P.Index × Q.Index => tmul (P.cell i.1) (Q.cell i.2)) = ⊤ := by
  rw [← Finset.univ_product_univ, Finset.sup_product_left]
  simp_rw [← tmul_finset_sup_right]
  rw [← tmul_finset_sup_left, P.cover, Q.cover, tmul_top]

/-- Two finite partitions give a rectangular partition. -/
def prod (P : Observation μ) (Q : Observation ν) : Observation (μ.prod ν) where
  Index := P.Index × Q.Index
  cell i := tmul (P.cell i.1) (Q.cell i.2)
  disjoint := by
    intro i j ne
    rw [disjoint_iff, tmul_inf_tmul]
    by_cases e : i.1 = j.1
    · rw [(Q.disjoint (fun h => ne (Prod.ext e h))).eq_bot, tmul_bot_right]
    rw [(P.disjoint e).eq_bot, tmul_bot_left]
  cover := product_cover P Q
  positive i := by rw [prod_tmul]; exact mul_ne_zero (P.positive _) (Q.positive _)

theorem Refines.prod {P P' : Observation μ} {Q Q' : Observation ν}
    (h : P.Refines P') (k : Q.Refines Q') : (P.prod Q).Refines (P'.prod Q') := by
  rintro ⟨i, j⟩
  obtain ⟨l, hl⟩ := h i
  obtain ⟨r, hr⟩ := k j
  exact ⟨(l, r), rectangle_mono hl hr⟩

theorem Decides.prod {P : Observation μ} {Q : Observation ν} {A : X} {B : Y}
    (h : P.Decides A) (k : Q.Decides B) : (P.prod Q).Decides (tmul A B) := by
  rintro ⟨i, j⟩
  change tmul (P.cell i) (Q.cell j) ≤ _ ∨ Disjoint (tmul (P.cell i) (Q.cell j)) _
  rcases h i with a | a
  · rcases k j with b | b
    · exact .inl (rectangle_mono a b)
    exact .inr (by rw [disjoint_iff, tmul_inf_tmul, b.eq_bot, tmul_bot_right])
  exact .inr (by rw [disjoint_iff, tmul_inf_tmul, a.eq_bot, tmul_bot_left])

end Observation

theorem AtZero.SmallCells.prod [IsProbabilityValuation ν] (small : AtZero.SmallCells μ)
    (Q : Observation ν) : AtZero.SmallCells (μ.prod ν) := by
  intro ε pos
  obtain ⟨P, hp⟩ := small ε pos
  refine ⟨P.prod Q, ?_⟩
  rintro ⟨i, j⟩
  refine le_trans ?_ (hp i)
  change ((μ.prod ν) (tmul (P.cell i) (Q.cell j))).toReal ≤ (μ (P.cell i)).toReal
  rw [prod_tmul, ENNReal.toReal_mul]
  apply mul_le_of_le_one_right ENNReal.toReal_nonneg
  have le := ENNReal.toReal_mono (ν.measure_ne_top ⊤) (ν.le_map_top (Q.cell j))
  rwa [IsProbabilityValuation.measure_top, ENNReal.toReal_one] at le

namespace ObservationFiltration

def prod (F : ObservationFiltration μ) (G : ObservationFiltration ν) :
    ObservationFiltration (μ.prod ν) where
  atTime n := (F.atTime n).prod (G.atTime n)
  refine h := (F.refine h).prod (G.refine h)

omit [DecidableEq X] in
theorem Observable.join {F : ObservationFiltration μ} {A : ℕ → X}
    (h : ∀ i, F.Observable (A i)) : F.Observable (σSup A) := by
  choose V eq dec using h
  let W (n : ℕ) := V n.unpair.1 n.unpair.2
  refine ⟨W, le_antisymm (σSup_le _ _ fun n => ?_) (σSup_le _ _ fun i => ?_),
    fun i => dec _ _⟩
  · exact (le_σSup (V n.unpair.1) n.unpair.2).trans ((eq _).le.trans (le_σSup A _))
  rw [← eq i]
  apply σSup_le
  intro j
  simpa only [W, Nat.unpair_pair] using le_σSup W (Nat.pair i j)

theorem Generates.prod {F : ObservationFiltration μ} {G : ObservationFiltration ν}
    (hf : F.Generates) (hg : G.Generates) : (F.prod G).Generates := by
  intro W
  obtain ⟨a, b, rfl⟩ := exists_rectangles W
  apply Observable.join
  intro i
  obtain ⟨A, ha, da⟩ := hf (a i)
  obtain ⟨B, hb, db⟩ := hg (b i)
  rw [← ha, ← hb, tmul_σSup_left]
  apply Observable.join
  intro j
  rw [tmul_σSup_right]
  refine ⟨_, rfl, fun l => ?_⟩
  obtain ⟨m, h⟩ := da j
  obtain ⟨n, k⟩ := db l
  exact ⟨max m n, (h.mono (F.refine (le_max_left m n))).prod
    (k.mono (G.refine (le_max_right m n)))⟩

end ObservationFiltration
end
end LocaleLean.Integration
