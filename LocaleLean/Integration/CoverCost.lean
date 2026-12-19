/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/

import LocaleLean.Integration.LocalDeadlines
import LocaleLean.Integration.BorelCantelli

/-! # The cheapest countable clopen cover

Finite prices can fail countable additivity. On a clopen-generated
σ-frame the infimum of the cost of a countable cover gives the largest
σ-valuation bounded by the prices of all clopens.
-/

open scoped ENNReal
namespace LocaleLean.Integration
open SigmaValuation SigmaCompleteLattice
noncomputable section
variable {X : Type*} [SigmaFrame X]

/-- A normalized price satisfying the finite partition rule. -/
structure ClopenPrice (X : Type*) [SigmaFrame X] where
  pay : Clopen X → ℝ≥0∞
  zero : pay ⊥ = 0
  one : pay ⊤ = 1
  split : ∀ A B, pay (A ⊓ B) + pay (A ⊓ Bᶜ) = pay A

namespace ClopenPrice
variable (p : ClopenPrice X)

/-- A countable family of tickets must guarantee coverage on U. -/
def cost (U : X) : ℝ≥0∞ :=
  ⨅ C : ℕ → Clopen X, ⨅ (_ : U ≤ σSup fun n => (C n).elt), ∑' n, p.pay (C n)

theorem cost_le {U : X} (C : ℕ → Clopen X) (h : U ≤ σSup fun n => (C n).elt) :
    p.cost U ≤ ∑' n, p.pay (C n) :=
  iInf_le_of_le C (iInf_le _ h)

theorem mono : Monotone p.cost := by
  intro U V le
  apply le_iInf₂
  exact fun C h => p.cost_le C (le.trans h)

theorem cost_clopen (C : Clopen X) : p.cost C.elt ≤ p.pay C := by
  let f : ℕ → Clopen X := fun i => if i = 0 then C else ⊥
  refine (p.cost_le f (le_σSup (fun n => (f n).elt) 0)).trans_eq ?_
  rw [tsum_eq_single 0]
  · simp [f]
  · exact fun i hi => by simp [f, hi, p.zero]

theorem cost_top : p.cost ⊤ ≤ 1 := (p.cost_clopen ⊤).trans_eq p.one
theorem cost_bot : p.cost ⊥ = 0 := le_zero_iff.mp ((p.cost_clopen ⊥).trans_eq p.zero)

theorem finite (U : X) : p.cost U ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top ((p.mono le_top).trans p.cost_top)

theorem cover_lt {U : X} {ε : ℝ≥0∞} (h : p.cost U < ε) :
    ∃ C : ℕ → Clopen X, U ≤ (σSup fun n => (C n).elt) ∧ (∑' n, p.pay (C n)) < ε := by
  obtain ⟨C, h⟩ := iInf_lt_iff.mp h
  obtain ⟨le, lt⟩ := iInf_lt_iff.mp h
  exact ⟨C, le, lt⟩

theorem subadditive (U : ℕ → X) : p.cost (σSup U) ≤ ∑' n, p.cost (U n) := by
  apply ENNReal.le_of_forall_pos_le_add
  intro ε pos _
  obtain ⟨e, ep, small⟩ := ENNReal.exists_pos_sum_of_countable'
    (ε := (ε : ℝ≥0∞)) (by simpa using pos.ne') ℕ
  choose C cov cheap using fun i => p.cover_lt (ENNReal.lt_add_right (p.finite (U i)) (ep i).ne')
  let D := fun n => C (Nat.unpair n).1 (Nat.unpair n).2
  have h : σSup U ≤ σSup fun n => (D n).elt := by
    apply σSup_le
    intro i
    refine (cov i).trans (σSup_le _ _ fun j => ?_)
    simpa only [D, Nat.unpair_pair] using (le_σSup (fun n => (D n).elt) (Nat.pair i j))
  refine (p.cost_le D h).trans ?_
  rw [← Nat.pairEquiv.tsum_eq (fun n => p.pay (D n))]
  have s : (∑' n : ℕ × ℕ, p.pay (D (Nat.pairEquiv n))) = ∑' i, ∑' j, p.pay (C i j) := by
    rw [← tsum_prod]
    apply tsum_congr
    rintro ⟨i, j⟩
    change p.pay (D (Nat.pair i j)) = _
    simp only [D, Nat.unpair_pair]
  rw [s]
  exact (tsum_le_tsum (fun i => (cheap i).le)).trans
    ((tsum_add).trans_le (add_le_add le_rfl small.le))

theorem union (U V : X) : p.cost (U ⊔ V) ≤ p.cost U + p.cost V := by
  let f : ℕ → X := fun i => if i = 0 then U else if i = 1 then V else ⊥
  refine (p.mono (sup_le (le_σSup f 0) (le_σSup f 1))).trans ((p.subadditive f).trans_eq ?_)
  rw [tsum_eq_add_tsum_ite 0, tsum_eq_single 1]
  · simp [f]
  · intro i hi
    by_cases e : i = 0 <;> simp [f, e, hi, p.cost_bot]

theorem cut (U : X) (A : Clopen X) :
    p.cost (U ⊓ A.elt) + p.cost (U ⊓ A.compl) = p.cost U := by
  apply le_antisymm
  · apply le_iInf₂
    intro C cov
    have h (B : Clopen X) : U ⊓ B.elt ≤ σSup fun n => (C n ⊓ B).elt := by
      have a := inf_le_inf_right B.elt cov
      rw [SigmaFrame.σSup_inf_eq] at a
      exact a
    refine (add_le_add (p.cost_le _ (h A)) (p.cost_le _ (h Aᶜ))).trans_eq ?_
    rw [← tsum_add]
    exact tsum_congr fun n => p.split _ _
  · have e := p.union (U ⊓ A.elt) (U ⊓ A.compl)
    rwa [← inf_sup_left, A.isCompl'.sup_eq_top, inf_top_eq] at e

/-- Remove earlier tickets from each clopen. Every finite sum of the
remaining costs is the cost of the corresponding finite union. -/
theorem continuity_clopen (C : ℕ → Clopen X) :
    p.cost (σSup fun n => (C n).elt) = ⨆ n, p.cost (partialSup (fun i => (C i).elt) n) := by
  let A : ℕ → Clopen X := Nat.rec ⊥ (fun n a => C n ⊔ a)
  have prev (n) : (A n).elt = partialSup (fun i => (C i).elt) n := by
    induction n with
    | zero => rw [partialSup_zero]; rfl
    | succ n ih => rw [partialSup_succ, ← ih]; rfl
  let D (n) := (C n).elt ⊓ (A n).compl
  have step (n) : (A (n+1)).elt = (C n).elt ⊔ (A n).elt := rfl
  have split (n) : p.cost (A (n+1)).elt = p.cost (A n).elt + p.cost (D n) := by
    have e := p.cut (A (n+1)).elt (A n)
    rw [step, inf_eq_right.mpr le_sup_right, inf_sup_right, (A n).isCompl'.inf_eq_bot,
      sup_bot_eq] at e
    rw [step]
    exact e.symm
  have sum (n) : (∑ i ∈ Finset.range n, p.cost (D i)) = p.cost (A n).elt := by
    induction n with
    | zero => exact (Finset.sum_range_zero _).trans p.cost_bot.symm
    | succ n ih => rw [Finset.sum_range_succ, ih, split]
  have le (n) : (A n).elt ≤ σSup D := by
    induction n with
    | zero => exact bot_le
    | succ n ih =>
      rw [step]
      refine sup_le ?_ ih
      have a : (C n).elt ≤ D n ⊔ (A n).elt := by
        unfold D
        rw [sup_inf_right, (A n).isCompl'.symm.sup_eq_top, inf_top_eq]
        exact le_sup_left
      exact a.trans (sup_le (le_σSup D n) ih)
  apply le_antisymm
  · refine (p.mono (σSup_le _ _ (fun n => le_sup_left.trans (le (n + 1))))).trans
      ((p.subadditive D).trans_eq ?_)
    rw [ENNReal.tsum_eq_iSup_nat]
    exact iSup_congr fun n => (sum n).trans (congrArg p.cost (prev n))
  · exact iSup_le fun n => p.mono (partialSup_le_σSup _ n)

variable (gen : ClopenGenerated X)
include gen in
theorem continuous {U : ℕ → X} (h : Monotone U) :
    p.cost (σSup U) = ⨆ n, p.cost (U n) := by
  choose C e using fun i => gen (U i)
  let D (n) := C (Nat.unpair n).1 (Nat.unpair n).2
  have le (n) : (D n).elt ≤ U (Nat.unpair n).1 :=
    (le_σSup (fun j => (C (Nat.unpair n).1 j).elt) (Nat.unpair n).2).trans_eq (e _)
  have cov : σSup U ≤ σSup fun n => (D n).elt := by
    apply σSup_le
    intro i
    rw [← e i]
    apply σSup_le
    intro j
    simpa only [D, Nat.unpair_pair] using le_σSup (fun n => (D n).elt) (Nat.pair i j)
  have part (n) : ∃ i, partialSup (fun j => (D j).elt) n ≤ U i := by
    induction n with
    | zero => exact ⟨0, by simp⟩
    | succ n ih =>
      obtain ⟨i, hi⟩ := ih
      rw [partialSup_succ]
      exact ⟨max (Nat.unpair n).1 i, sup_le ((le n).trans (h (le_max_left _ _)))
        (hi.trans (h (le_max_right _ _)))⟩
  apply le_antisymm
  · refine (p.mono cov).trans ?_
    rw [p.continuity_clopen]
    apply iSup_le
    intro n
    obtain ⟨i, hi⟩ := part n
    exact (p.mono hi).trans (le_iSup (fun i => p.cost (U i)) i)
  · exact iSup_le fun n => p.mono (le_σSup U n)

private theorem modular_clopen (U : X) (C : Clopen X) :
    p.cost U + p.cost C.elt = p.cost (U ⊔ C.elt) + p.cost (U ⊓ C.elt) := by
  have e := p.cut (U ⊔ C.elt) C
  rw [inf_eq_right.mpr le_sup_right, inf_sup_right, C.isCompl'.inf_eq_bot, sup_bot_eq] at e
  rw [← e, ← p.cut U C]
  ac_rfl

include gen in
theorem modular (U V : X) :
    p.cost U + p.cost V = p.cost (U ⊔ V) + p.cost (U ⊓ V) := by
  obtain ⟨C, m, e⟩ := TailLaw.increasing_clopens gen V
  have l : Monotone (fun n => (C n).elt) := fun _ _ h => m h
  have a : Monotone (fun n => U ⊔ (C n).elt) := fun _ _ h => sup_le_sup le_rfl (l h)
  have b : Monotone (fun n => U ⊓ (C n).elt) := fun _ _ h => inf_le_inf_left _ (l h)
  rw [← e, sup_σSup_eq, SigmaFrame.inf_σSup_eq, p.continuous gen l, p.continuous gen a,
    p.continuous gen b, ENNReal.add_iSup, ENNReal.iSup_add_iSup_of_monotone
      (f := fun n => p.cost (U ⊔ (C n).elt)) (g := fun n => p.cost (U ⊓ (C n).elt))
      (p.mono.comp a) (p.mono.comp b)]
  exact iSup_congr fun n => p.modular_clopen U (C n)

/-- The σ-continuous part of the finite prices. -/
def valuation : SigmaValuation X where
  toFun := p.cost
  map_bot' := p.cost_bot
  monotone' := p.mono
  modular' := p.modular gen
  σcontinuous' _ h := p.continuous gen h

instance : IsFiniteValuation (p.valuation gen) := ⟨p.finite ⊤⟩

/-- The cost valuation is greatest among σ-valuations dominated on clopens. -/
theorem greatest (ν : SigmaValuation X) :
    (∀ U, ν U ≤ p.valuation gen U) ↔ ∀ C : Clopen X, ν C.elt ≤ p.pay C := by
  constructor
  · exact fun h C => (h _).trans (p.cost_clopen C)
  intro h U
  change ν U ≤ p.cost U
  apply le_iInf₂
  intro C cov
  exact (ν.mono cov).trans ((TailLaw.countable_subadditive _ ν).trans
    (tsum_le_tsum fun i => h (C i)))

end ClopenPrice
end
end LocaleLean.Integration
