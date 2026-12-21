/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.CoframeDescent
import LocaleLean.Integration.IntervalCharge
import LocaleLean.Integration.UniversalCarriers

/-! # The common zeros of all finite laws on a coframe quotient

Even a valuation of infinite total price cannot give a common zero a
strictly positive finite price. At every other element a probability
can concentrate all its mass. This dichotomy follows from the least
lift of the element and is intrinsic to the quotient.
-/

open scoped ENNReal
open Order Order.IsCoframeMap SigmaCompleteLattice
noncomputable section
namespace SigmaValuation
open SigmaSublocale (openSub openSub_top openSub_bot openSub_mono openSub_sup openSub_inf)

def commonNull (K : Type*) [CompleteLattice K] : Set K :=
  {y | ∀ ρ : RegionLaw K, ρ y = 0}

theorem commonNull_lower (K : Type*) [CompleteLattice K] : IsLowerSet (commonNull K) :=
  fun _ _ h e ρ => bot_unique ((ρ.val.mono h).trans (e ρ).le)

theorem map_commonNull {K M : Type*} [CompleteLattice K] [CompleteLattice M]
    (e : K ≃o M) {x : K} (h : x ∈ commonNull K) : e x ∈ commonNull M := by
  intro ρ
  have t : (ρ.val.reindex e) ⊤ = ρ ⊤ := congrArg ρ.val e.map_top
  exact h ⟨_,⟨t.trans_ne (ρ.val.measure_ne_top _)⟩⟩

theorem commonNull_map {K M : Type*} [CompleteLattice K] [CompleteLattice M]
    (e : K ≃o M) (x : K) : e x ∈ commonNull M ↔ x ∈ commonNull K :=
  ⟨fun h => by simpa only [e.symm_apply_apply] using map_commonNull e.symm h,map_commonNull e⟩

namespace RegionLaw
open FiniteLaw
variable {X K : Type*} [SigmaFrame X] [Coframe K] {F : SigmaSublocale X → K}
  (m : IsCoframeMap F) (o : Function.Surjective F) (ρ : RegionLaw K)
local notation "L" => SigmaSublocale X

variable {η : FiniteLaw X} (f : Random.IsFaithful η.val) (u : UniversalExtension X)

include m in
theorem carries_of_local_price {y : K} {p : SigmaValuation K} (a : p y ≠ 0) (b : p y ≠ ∞) :
    CarriesProbability (leastLift F y) := by
  apply carries_iff_price.mpr
  refine ⟨finiteCut m p y b,?_⟩
  rw [full_iff.mpr (finiteCut_carrier _ _ _ _)]
  exact (cutPrice_top m p y).trans_ne a

include m o in
theorem concentrates {y : K} (c : ComplementedCCC (SigmaSublocale X))
    (u : UniversalExtension X) (h : CarriesProbability (leastLift F y)) :
    ∃ ρ : RegionLaw K, ρ ⊤ = 1 ∧ ρ y = 1 := by
  obtain ⟨μ,t,k⟩ := carries_iff_carrier.mp h
  have l : μ.carrier ≤ support F := k.trans (m.gc_lift.monotone_l le_top)
  obtain ⟨ρ,e,_⟩ := (exists_of_continuity m o c (u μ)).mpr l
  refine ⟨ρ,(ρ.restrict_top m).symm.trans (e.symm ▸ t : restrict m ρ ⊤ = 1),?_⟩
  have r := ρ.price_eq m c (u _) (leastLift F y)
  rwa [m.map_lift o,e,full_iff.mpr k,t,eq_comm] at r

variable (c : ComplementedCCC (SigmaSublocale X)) {y : K}
include m o c u

theorem commonNull_iff :
    y ∈ commonNull K ↔ ¬ CarriesProbability (leastLift F y) := by
  refine ⟨fun h g => ?_,fun h ρ => Classical.byContradiction fun n =>
    h (carries_of_local_price m (p := ρ.val) n (ρ.val.measure_ne_top _))⟩
  obtain ⟨ρ,_,b⟩ := concentrates m o c u g
  exact one_ne_zero (b.symm.trans (h ρ))

theorem commonNull_iff_interval :
    y ∈ commonNull K ↔ ¬ IntervalProbability y := by
  constructor
  · intro h k
    obtain ⟨_,a,b⟩ := interval_probability_iff.mp k
    exact (commonNull_iff m o u c).mp h (carries_of_local_price m a b)
  intro h ρ
  exact Classical.byContradiction fun n =>
    h (interval_probability_iff.mpr ⟨ρ.val,n,ρ.val.measure_ne_top _⟩)

theorem commonNull_iff_continuous :
    y ∈ commonNull K ↔ ¬ IntervalContinuous y := by
  refine ⟨fun h ⟨p,t,_⟩ => (commonNull_iff_interval m o u c).mp h ⟨p,t⟩,fun h ρ => ?_⟩
  by_contra n
  exact h (interval_continuous_iff.mpr
    ⟨ρ.val,fun S d a _ => ρ.cocontinuous m o c u S d a,n,ρ.val.measure_ne_top _⟩)

omit c in
include f in
theorem commonNull_iff_rare : y ∈ commonNull K ↔ IsRare (leastLift F y) := by
  rw [commonNull_iff m o u (complemented_ccc f),u.carries_iff η f,not_not]

omit c in
include f in
theorem commonNull_iff_price : y ∈ commonNull K ↔ η.price (leastLift F y) = 0 := by
  rw [commonNull_iff_rare m o f u,(u η).zero_iff_rare,η.carrier_top.mpr f]
  rfl

end RegionLaw
end SigmaValuation
end
