/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/

import LocaleLean.Integration.FinitePrices
import LocaleLean.Integration.FiniteCoherence
import LocaleLean.Integration.DenseLimits

/-! # Any countable list of prices and all clopen prices

Near one dense null region any finitely additive pricing can be imitated
on each prescribed countable family by a single decreasing sequence.
A sequence that works on all clopens exists exactly when the price of
certainty has no countable discount. Even binary prices on the null
region can distinguish these requirements on the ambient space.
-/

open scoped ENNReal Topology
namespace LocaleLean.Integration
open SigmaValuation SigmaCompleteLattice Filter
noncomputable section
universe u
variable {X : Type u} [SigmaFrame X]

/-- Use only those bets pulled back from the earlier report space. -/
def ClopenPrice.map {Y : Type u} [SigmaFrame Y] (p : ClopenPrice Y) (h : X →σ Y) :
    ClopenPrice X where
  pay A := p.pay (A.map h)
  zero := by rw [show (⊥ : Clopen X).map h = ⊥ from Clopen.ext h.map_bot, p.zero]
  one := by rw [show (⊤ : Clopen X).map h = ⊤ from Clopen.ext h.map_top, p.one]
  split A B := by
    rw [show (A ⊓ B).map h = A.map h ⊓ B.map h from Clopen.ext (h.map_inf _ _),
      show (A ⊓ Bᶜ).map h = A.map h ⊓ (B.map h)ᶜ from Clopen.ext (h.map_inf _ _),
      p.split]

namespace AtZero
variable {μ : SigmaValuation X} [IsFiniteValuation μ] {U : ℕ → X}

/-- Diagonalize over any requested countable list, retaining the
original filter of reports throughout. -/
theorem countable_prices (supp : ∀ W, μ W = 0 → W = ⊥) (anti : Antitone U)
    (every : ∀ ν : SigmaValuation X, IsProbabilityValuation ν →
      ∃ V, Approach μ U V ∧ ClopenLimit μ ν V)
    (p : ClopenPrice X) (C : ℕ → Clopen X) :
    ∃ V, Approach μ U V ∧ ∀ i,
      Tendsto (fun n => price μ (C i).elt (V n)) atTop (𝓝 (p.pay (C i)).toReal) := by
  classical
  let r (n : ℕ) := 1 / (n+1 : ℝ)
  have step (n j : ℕ) : ∃ k ≥ j, ∃ W : X, U k ≤ W ∧ W ≤ U j ∧ 0 < (μ W).toReal ∧
      ∀ i ≤ n, dist (price μ (C i).elt W) (p.pay (C i)).toReal < r n := by
    obtain ⟨ν, prob, eq⟩ := ClopenPrice.finite_match μ supp p ((Finset.range (n+1)).image C)
    obtain ⟨V, a, lim⟩ := every ν prob
    have ev : ∀ᶠ m in atTop, ∀ i ∈ Finset.range (n+1),
        dist (price μ (C i).elt (V m)) (p.pay (C i)).toReal < r n := by
      apply (eventually_all_finset _).mpr
      intro i hi
      rw [← eq _ (Finset.mem_image_of_mem C hi)]
      exact Metric.tendsto_nhds.mp (lim (C i)) _ (by unfold r; positivity)
    obtain ⟨m, mj, ok⟩ := ((eventually_ge_atTop j).and ev).exists
    obtain ⟨k, sub⟩ := a.contains m
    exact ⟨max j k, le_max_left _ _, V m, (anti (le_max_right _ _)).trans sub,
      (a.inside m).trans (anti mj), a.pos m,
      fun i le => ok i (Finset.mem_range.mpr (Nat.lt_succ_iff.mpr le))⟩
  choose next ge W spec using step
  let k : ℕ → ℕ := Nat.rec 0 (fun n j => next n j + 1)
  let V (n : ℕ) := W n (k n)
  have after (n : ℕ) : n ≤ k n := by
    induction n with
    | zero => exact le_rfl
    | succ n ih => exact Nat.succ_le_succ (ih.trans (ge n (k n)))
  have hi (n) : V n ≤ U (k n) := (spec n (k n)).2.1
  have lo (n) : U (k (n+1)) ≤ V n :=
    (anti (Nat.le_succ (next n (k n)))).trans (spec n (k n)).1
  refine ⟨V, ⟨antitone_nat_of_succ_le (fun n => (hi (n+1)).trans (lo n)),
    fun n => (spec n (k n)).2.2.1, fun n => (hi n).trans (anti (after n)),
    fun n => ⟨_, lo n⟩⟩, fun i => Metric.tendsto_nhds.mpr fun ε he => ?_⟩
  filter_upwards [eventually_ge_atTop i,
    tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds he)] with n hn hr
  exact ((spec n (k n)).2.2.2 i hn).trans hr

end AtZero
end
end LocaleLean.Integration

namespace CantorSpace.RareBlocks
open LocaleLean.Integration AtZero SigmaValuation Filter
noncomputable section

theorem any_countable_prices (p : ClopenPrice RandomOpens) (C : ℕ → Clopen RandomOpens) :
    ∃ V, Approach randomValuation neighborhoods V ∧ ∀ i,
      Tendsto (fun n => price randomValuation (C i).elt (V n)) atTop (𝓝 (p.pay (C i)).toReal) := by
  refine countable_prices (fun W z =>
    (randomValuation_faithful ⊥ W bot_le (randomValuation.map_bot.trans z.symm)).symm)
    neighborhoods_anti (fun ν _ => ?_) p C
  obtain ⟨V, a, _, h, _⟩ := any_clopen_law ν
  exact ⟨V, a, h⟩

/-- Removing the countability restriction forces the full cover test. -/
theorem all_prices_iff (p : ClopenPrice RandomOpens) :
    (∃ V, Approach randomValuation neighborhoods V ∧
      ∀ C : Clopen RandomOpens, Tendsto (fun n => price randomValuation C.elt (V n))
        atTop (𝓝 (p.pay C).toReal)) ↔ p.cost ⊤ = 1 := by
  constructor
  · rintro ⟨V, a, lim⟩
    have : ∀ n, IsProbabilityValuation (onReport randomValuation (V n)) :=
      fun n => onReport_prob _ (a.pos n)
    exact ClopenPrice.cost_of_limit (fun n => onReport randomValuation (V n)) p
      (fun C => by simp_rw [onReport_price]; exact lim C)
  intro h
  obtain ⟨ν, _, eq⟩ := (p.extension_iff random_clopen_cover).mpr h
  obtain ⟨V, a, _, lim, _⟩ := any_clopen_law ν
  exact ⟨V, a, fun C => by rw [← eq]; exact lim C⟩

/-- On the same dense null region, each apparent stream supplies
binary prices whose restriction to old bets passes the countable-list
test above but fails the all-clopen test. -/
theorem binary_discount (x : ℕ → Bool) :
    ∃ p : ClopenPrice (infiniteLocus average).Quotient, p.Binary ∧
      (∀ n, p.pay (((prefixCylinder fun i : Fin n => x i).map randomMap).map
        (SigmaSublocale.Quotient.mkHom (infiniteLocus average))) = 1) ∧
      (p.map (SigmaSublocale.Quotient.mkHom (infiniteLocus average))).cost ⊤ = 0 := by
  obtain ⟨p, bin, yes⟩ := binary_stream x
  let q := p.map (SigmaSublocale.Quotient.mkHom (infiniteLocus average))
  let ν := q.valuation random_clopen_cover
  have : IsFiniteValuation ν := ⟨q.finite ⊤⟩
  have cover (n : ℕ) : ν ⊤ ≤ ν (matchWord x n) := by
    let A := (prefixCylinder (fun i : Fin n => x i)).map randomMap
    have pay : q.pay A = 1 := yes n
    have e := q.split ⊤ A
    rw [top_inf_eq, top_inf_eq, q.one, pay] at e
    have z : q.pay Aᶜ = 0 :=
      (ENNReal.add_right_inj ENNReal.one_ne_top).mp (e.trans (add_zero _).symm)
    have zero : ν A.compl = 0 := le_zero_iff.mp ((q.cost_clopen Aᶜ).trans z.le)
    have h := ν.map_sup_of_Disjoint A.isCompl'.disjoint
    rw [A.isCompl'.sup_eq_top, zero, add_zero] at h
    exact h.le
  have zero := ge_of_tendsto (matchWord_vanishes ν x)
    (Eventually.of_forall fun n => ENNReal.toReal_mono (ν.measure_ne_top _) (cover n))
  exact ⟨p, bin, yes, ((ENNReal.toReal_eq_zero_iff _).mp
    (le_antisymm zero ENNReal.toReal_nonneg)).resolve_right (ν.measure_ne_top _)⟩

end
end CantorSpace.RareBlocks
