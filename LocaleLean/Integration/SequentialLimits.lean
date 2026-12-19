/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/

import LocaleLean.Integration.DiscreteLimits
import LocaleLean.Integration.NullBets

/-! # Limits on all clopens are automatically countably coherent

Every sequential limit of probability σ-valuations on the clopens of
a clopen-generated σ-frame extends to a unique probability σ-valuation.
The first successful member of any clopen cover is a total search. All
predicates on it are themselves clopen. Hence convergence on clopens
precludes a discount on the price of the cover.
-/

open scoped ENNReal Topology
namespace LocaleLean.Integration.ClopenPrice
open SigmaValuation SigmaCompleteLattice Filter
noncomputable section
variable {X : Type*} [SigmaFrame X]

theorem pay_sup_le (p : ClopenPrice X) (A B : Clopen X) :
    p.pay (A ⊔ B) ≤ p.pay A + p.pay B := by
  rw [← p.split (A ⊔ B) A, inf_eq_right.mpr le_sup_left, inf_sup_right, inf_compl_eq_bot,
    bot_sup_eq]
  exact add_le_add le_rfl (p.pay_mono inf_le_left)

theorem seen_le (p : ClopenPrice X) (C : ℕ → Clopen X) (k : ℕ) :
    p.pay (Search.seen C k) ≤ ∑' i, p.pay (C i) := by
  rw [ENNReal.tsum_eq_iSup_nat]
  refine le_iSup_of_le k ?_
  induction k with
  | zero => rw [Finset.sum_range_zero]; exact p.zero.le
  | succ n ih =>
    rw [Search.seen_step, Finset.sum_range_succ, add_comm]
    exact (p.pay_sup_le _ _).trans (add_le_add le_rfl ih)

variable (Q : ℕ → SigmaValuation X) [∀ n, IsProbabilityValuation (Q n)]

/-- The finite rules pass directly to limits. -/
theorem limit_price {r : Clopen X → ℝ}
    (lim : ∀ C : Clopen X, Tendsto (fun n => (Q n C.elt).toReal) atTop (𝓝 (r C))) :
    ∃ p : ClopenPrice X, ∀ C, (p.pay C).toReal = r C := by
  have nonneg (C) : 0 ≤ r C := ge_of_tendsto (lim C)
    (Eventually.of_forall fun _ => ENNReal.toReal_nonneg)
  have l (C : Clopen X) :
      Tendsto (fun n => Q n C.elt) atTop (𝓝 (ENNReal.ofReal (r C))) := by
    simpa only [ENNReal.ofReal_toReal ((Q _).measure_ne_top _)] using
      ENNReal.tendsto_ofReal (lim C)
  have z : ENNReal.ofReal (r ⊥) = 0 := tendsto_nhds_unique (l ⊥)
    (tendsto_const_nhds.congr' (Eventually.of_forall fun n => (Q n).map_bot.symm))
  have o : ENNReal.ofReal (r ⊤) = 1 := tendsto_nhds_unique (l ⊤)
    (tendsto_const_nhds.congr' (Eventually.of_forall fun n => (ofLaw (Q n)).one.symm))
  have split (A B : Clopen X) :
      ENNReal.ofReal (r (A ⊓ B)) + ENNReal.ofReal (r (A ⊓ Bᶜ)) = ENNReal.ofReal (r A) :=
    tendsto_nhds_unique ((l _).add (l _)) ((l A).congr'
      (Eventually.of_forall fun n => ((ofLaw (Q n)).split A B).symm))
  exact ⟨⟨fun C => ENNReal.ofReal (r C), z, o, split⟩,
    fun C => ENNReal.toReal_ofReal (nonneg C)⟩

/-- A limiting price list obtained this way passes every countable cover. -/
theorem cost_of_limit (p : ClopenPrice X)
    (lim : ∀ C : Clopen X, Tendsto (fun n => (Q n C.elt).toReal) atTop (𝓝 (p.pay C).toReal)) :
    p.cost ⊤ = 1 := by
  refine le_antisymm p.cost_top (le_of_not_gt fun bad => ?_)
  obtain ⟨C, cov, cheap⟩ := p.cover_lt bad
  let D := Search.seen C
  have mono : Monotone (fun k => (D k).elt) := monotone_nat_of_le_succ fun k =>
    (show (D k).elt ≤ (C k).elt ⊔ (D k).elt from le_sup_right)
  have cover : σSup (fun k => (D k).elt) = ⊤ := by
    simp_rw [D, Search.seen_eq]
    rw [← σSup_eq_σSup_partialSup]
    exact top_unique cov
  let T := Search.firstAnswer D cover
  have l (k) : Tendsto (fun n => (Q n (T (Set.Iic k))).toReal)
      atTop (𝓝 (p.pay (D k)).toReal) := by
    rw [show T (Set.Iic k) = _ from Search.firstAnswer_by D cover mono k]
    exact lim (D k)
  have fin := ne_top_of_le_ne_top ENNReal.one_ne_top cheap.le
  have lt := (ENNReal.toReal_lt_toReal fin ENNReal.one_ne_top).mpr cheap
  rw [ENNReal.toReal_one] at lt
  obtain ⟨k, hk⟩ := Search.no_escape Q T l (fun S => ⟨_, lim (Search.test T S)⟩) lt
  exact hk.not_ge (ENNReal.toReal_mono fin (p.seen_le C k))

/-- Convergence of each individual clopen price forces one probability
law giving all these limits. No fittedness or reference law is required. -/
theorem sequential_limit (gen : ClopenGenerated X) {r : Clopen X → ℝ}
    (lim : ∀ C : Clopen X, Tendsto (fun n => (Q n C.elt).toReal) atTop (𝓝 (r C))) :
    ∃! ν : SigmaValuation X, IsProbabilityValuation ν ∧
      ∀ C : Clopen X, (ν C.elt).toReal = r C := by
  obtain ⟨p, pay⟩ := limit_price Q lim
  have conv (C : Clopen X) :
      Tendsto (fun n => (Q n C.elt).toReal) atTop (𝓝 (p.pay C).toReal) := by
    rw [pay]; exact lim C
  obtain ⟨ν, prob, eq⟩ := (p.extension_iff gen).mpr (cost_of_limit Q p conv)
  have yes (C : Clopen X) : (ν C.elt).toReal = r C := by rw [eq, pay]
  refine ⟨ν, ⟨prob, yes⟩, ?_⟩
  rintro ρ ⟨hρ, h⟩
  apply SigmaValuation.ext
  intro W
  obtain ⟨C, m, rfl⟩ := TailLaw.increasing_clopens gen W
  have mon : Monotone (fun k => (C k).elt) := fun _ _ le => m le
  rw [ρ.σcontinuous mon, ν.σcontinuous mon]
  apply iSup_congr
  intro k
  exact (ENNReal.toReal_eq_toReal_iff' (ρ.measure_ne_top _) (ν.measure_ne_top _)).mp
    ((h (C k)).trans (yes (C k)).symm)

end
end LocaleLean.Integration.ClopenPrice
