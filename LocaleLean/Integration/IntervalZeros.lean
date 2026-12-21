/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.UniversalZeros
import LocaleLean.Integration.QuotientCoframe
import LocaleLean.Integration.PriceLayers

/-! # Zero increments recognized within the bare interval

No relative countability hypothesis enters the criterion. In the
ordinary fitted case, equality with the lower price means exactly
that the lower interval admits no probability σ-valuation.
-/

open scoped ENNReal
open Order Order.IsCoframeMap SigmaCompleteLattice
noncomputable section
namespace SigmaValuation
open FiniteLaw IntervalWitness
variable {X : Type*} [SigmaFrame X] {A B : SigmaSublocale X}
  {η : FiniteLaw X} (f : Random.IsFaithful η.val) (u : UniversalExtension X)
local notation "L" => SigmaSublocale X

theorem FiniteLaw.price_sdiff (η : FiniteLaw X) (h : η.BooleanContinuity)
    (c : ComplementedCCC (SigmaSublocale X)) (l : A ≤ B) :
    η.price (B \ A) = η.price B - η.price A := by
  have r : IsRare (A ⊓ (B \ A)) := by
    intro y k
    exact rare_boundary A y (k.trans (sup_le_sup
      (inf_le_inf le_rfl sdiff_le_hnot) le_rfl))
  have e := η.price_modular A (B \ A)
  rw [sup_comm,sdiff_sup_cancel l,(boolean_iff_rare c _).mp h _ r,add_zero] at e
  rw [← e,ENNReal.add_sub_cancel_left (η.price_ne_top _)]

variable {K : Type*} [CompleteLattice K] (e : Set.Icc A B ≃o K)

include f u e in
theorem commonNull_interval (z : Set.Icc A B) :
    e z ∈ commonNull K ↔ η.price z.val = η.price A := by
  have l := z.property.1.trans z.property.2
  let := (coframe l e).quotientCoframe (onto l e)
  rw [RegionLaw.commonNull_iff_price (coframe l e) (onto l e) f u,
    lift e l z,η.price_sdiff (u η) (complemented_ccc f) z.property.1,
    tsub_eq_zero_iff_le]
  exact ⟨fun h => le_antisymm h (η.price_mono z.property.1),Eq.le⟩

include f u e in
theorem no_interval_probability (z : Set.Icc A B) :
    ¬ IntervalProbability (e z) ↔ η.price z.val = η.price A := by
  have l := z.property.1.trans z.property.2
  let := (coframe l e).quotientCoframe (onto l e)
  rw [← RegionLaw.commonNull_iff_interval (coframe l e) (onto l e) u (complemented_ccc f)]
  exact commonNull_interval f u e z

variable (μ : SigmaValuation X) [μ.IsFiniteValuation] (fit : SigmaSublocale.IsFitted X)
  (faith : Random.IsFaithful μ)
include faith fit

theorem samePrice_commonNull (z : Set.Icc A B) :
    z.val ∈ μ.samePrice A B ↔ e z ∈ commonNull K := by
  let ν : FiniteLaw X := ⟨μ,inferInstance⟩
  have k := ν.ordinary_iff.mpr (μ.approximate_of_fitted fit)
  rw [commonNull_interval (η := ν) faith (.fitted fit) e z,← k,← k]
  exact ⟨fun h => h.2,fun h => ⟨z.property,h⟩⟩

theorem samePrice_iff_no_probability (z : Set.Icc A B) :
    z.val ∈ μ.samePrice A B ↔ ¬ IntervalProbability (e z) := by
  let ν : FiniteLaw X := ⟨μ,inferInstance⟩
  rw [samePrice_commonNull e μ fit faith z,
    no_interval_probability (η := ν) faith (.fitted fit) e,
    commonNull_interval (η := ν) faith (.fitted fit) e]

theorem samePrice_intrinsic [Fact (A ≤ B)] (z : Set.Icc A B) :
    μ.outerSub z.val = μ.outerSub A ↔
      ¬ ∃ p : SigmaValuation (Set.Iic z), p.IsProbabilityValuation := by
  have r := samePrice_iff_no_probability (OrderIso.refl _) μ fit faith z
  exact (show μ.outerSub z.val = μ.outerSub A ↔ z.val ∈ μ.samePrice A B from
    ⟨fun h => ⟨z.property,h⟩,fun h => h.2⟩).trans r

end SigmaValuation
end
