/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.CoframeRestriction

/-! # Finite σ-valuations on an arbitrary coframe quotient

We use the least lift only to preserve joins. Equality on fibres of
the quotient then gives modularity and filtered continuity. The
quotient can fail to be a σ-sublocale lattice.
-/

open scoped ENNReal
open Order Order.IsCoframeMap SigmaCompleteLattice
noncomputable section
namespace SigmaValuation
open SigmaSublocale (openSub openSub_top openSub_bot openSub_mono openSub_sup openSub_inf)

namespace RegionLaw
open FiniteLaw
variable {X K : Type*} [SigmaFrame X] [Coframe K] {F : SigmaSublocale X → K}
  (m : IsCoframeMap F) (o : Function.Surjective F) (ρ : RegionLaw K)
local notation "L" => SigmaSublocale X

variable {μ : FiniteLaw X} (b : μ.BooleanContinuity) (z : VanishesOn F μ)

/-- Descend a Boolean price along any quotient on whose kernel it vanishes. -/
def descend (m : IsCoframeMap F) (o : Function.Surjective F)
    (b : μ.BooleanContinuity) (z : VanishesOn F μ) : RegionLaw K where
  val := {
    toFun y := μ.price (leastLift F y)
    map_bot' := by rw [m.gc_lift.l_bot,price_bot]
    monotone' := fun _ _ h => μ.price_mono (m.gc_lift.monotone_l h)
    modular' x y := by
      rw [price_modular]
      apply congrArg₂ (· + ·)
      · apply z.agree m
        rw [m.map_sup,m.map_lift o,m.map_lift o,m.map_lift o]
      apply z.agree m
      rw [m.map_inf,m.map_lift o,m.map_lift o,m.map_lift o]
    σcontinuous' a h := by
      change μ.price (leastLift F (⨆ i, a i)) = _
      rw [m.gc_lift.l_iSup]
      exact b.continuous (m.gc_lift.monotone_l.comp h) }
  finite := ⟨μ.price_ne_top _⟩

theorem descend_apply (y : K) : descend m o b z y = μ.price (leastLift F y) := rfl

theorem descend_map (A : L) : descend m o b z (F A) = μ.price A :=
  z.agree m (m.map_lift o _)

theorem restrict_descend : restrict m (descend m o b z) = μ := by
  ext x
  rw [restrict_apply,descend_map,price_open]

include m o in
theorem cocontinuous_of_prices (p : ∀ A, μ.price A = ρ (F A)) :
    ρ.val.IsCocontinuous := by
  intro S d n
  have r : DirectedOn (· ≥ ·) (leastLift F '' S) :=
    d.mono_comp (fun _ _ h => m.gc_lift.monotone_l h)
  have e := μ.price_cocontinuous _ r (n.image _)
  rw [p,m.map_sInf,Set.image_image,iInf_image] at e
  change ρ (sInf S) = ⨅ y ∈ S, ρ y
  simpa only [m.map_lift o,p,Set.image_id'] using e

theorem descend_cocontinuous : (descend m o b z).val.IsCocontinuous :=
  cocontinuous_of_prices m o _ (fun A => (descend_map m o b z A).symm)

variable (cc : ComplementedCCC (SigmaSublocale X)) (u : UniversalExtension X)
include m o

include cc in
theorem exists_of_continuity (b : μ.BooleanContinuity) :
    (∃! ρ : RegionLaw K, restrict m ρ = μ) ↔ μ.carrier ≤ support F := by
  refine ⟨fun ⟨ρ,e,_⟩ => e ▸ ρ.restrict_carrier m,fun l => ?_⟩
  let v := VanishesOn.of_support cc m b l
  refine ⟨_,restrict_descend m o b v,fun τ e => RegionLaw.ext fun y => ?_⟩
  obtain ⟨A,rfl⟩ := o y
  rw [descend_map,← τ.price_eq m cc (e.symm ▸ b) A,e]

include cc u

theorem cocontinuous : ρ.val.IsCocontinuous :=
  ρ.cocontinuous_of_prices m o (ρ.price_eq m cc (u _))

theorem restrict_le_iff {ρ τ : RegionLaw K} :
    restrict m ρ ≤ restrict m τ ↔ ρ ≤ τ := by
  rw [le_iff_prices]
  constructor
  · intro h y
    obtain ⟨A,rfl⟩ := o y
    change ρ (F A) ≤ τ (F A)
    rw [← ρ.price_eq m cc (u _) A,← τ.price_eq m cc (u _) A]
    exact h _
  intro h A
  rw [ρ.price_eq m cc (u _),τ.price_eq m cc (u _)]
  exact h _

def quotientIso :
    RegionLaw K ≃o {μ : FiniteLaw X // μ.carrier ≤ support F} :=
  OrderIso.ofSurjective (OrderEmbedding.ofMapLEIff
    (fun ρ => ⟨ρ.restrict m,ρ.restrict_carrier m⟩) fun _ _ => restrict_le_iff m o cc u) (by
      intro μ
      obtain ⟨ρ,e,_⟩ := (exists_of_continuity m o cc (u _)).mpr μ.property
      exact ⟨ρ,Subtype.ext e⟩)

end RegionLaw
end SigmaValuation
end
