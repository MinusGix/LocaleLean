/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.UnionCongruence
import LocaleLean.Integration.UnionValuations

/-! # The regions of a countably directed union as an inverse limit

Use direct images, which are left adjoints to the pullbacks of regions.
The order on families is pointwise. No surjectivity of any bonding
map is assumed.
-/

open SigmaSublocale
open SigmaCompleteLattice
noncomputable section
namespace SigmaFrame
variable {ι : Type*} [Preorder ι] {X : ι → Type*} [∀ i, SigmaFrame (X i)]
  {Y Z : Type*} [SigmaFrame Y] [SigmaFrame Z]
namespace DirectedUnion
variable (U : DirectedUnion X Y) {i j k : ι}

variable {B : ∀ i, SigmaSublocale (X i)}

def Coherent (B : ∀ i, SigmaSublocale (X i)) :=
  ∀ ⦃i j⦄ (h : i ≤ j), directImage (U.step h) (B j) = B i

/-- The inverse limit of the stage orders. -/
abbrev Sections := {B : ∀ i, SigmaSublocale (X i) // U.Coherent B}

def images (A : SigmaSublocale Y) : U.Sections :=
  ⟨fun i => directImage (U.inc i) A,fun _ _ h => U.image_step h A⟩

theorem images_le {A D : SigmaSublocale Y} : U.images A ≤ U.images D ↔ A ≤ D := by
  refine ⟨fun h x y r => ?_,fun l i => (gc_directImage_pullback (U.inc i)).monotone_l l⟩
  obtain ⟨i,a,b,rfl,rfl⟩ := U.pair x y
  exact h i a b r

variable {U}

theorem Coherent.persistent (h : U.Coherent B) : U.Persistent B :=
  fun _ _ l => (gc_directImage_pullback _ _ _).mp (h l).le

theorem Coherent.rel (h : U.Coherent B) (l : i ≤ j) (x y : X i) :
    (B j).rel (U.step l x) (U.step l y) ↔ (B i).rel x y := by
  change (directImage _ _).rel x y ↔ _
  rw [h l]

theorem Coherent.restrict (h : U.Coherent B) (i : ι) :
    directImage (U.inc i) h.persistent.region = B i := by
  apply SigmaSublocale.ext
  intro x y
  rw [show (directImage (U.inc i) h.persistent.region).rel x y ↔
    U.Related B (U.inc i x) (U.inc i y) from Iff.rfl,h.persistent.at_stage]
  exact ⟨by rintro ⟨j,l,p⟩; exact (h.rel l _ _).mp p,
    fun p => ⟨i,le_rfl,(h.rel le_rfl _ _).mpr p⟩⟩

variable (U)

/-- The inverse limit formula as an order isomorphism. -/
def regions : SigmaSublocale Y ≃o U.Sections :=
  OrderIso.ofSurjective (OrderEmbedding.ofMapLEIff U.images (fun _ _ => U.images_le))
    (fun B => ⟨B.property.persistent.region,Subtype.ext (funext B.property.restrict)⟩)

theorem regions_apply (A : SigmaSublocale Y) (i : ι) :
    (U.regions A).val i = directImage (U.inc i) A := rfl

theorem regions_symm (B : U.Sections) :
    U.regions.symm B = ⨅ i, pullback (U.inc i) (B.val i) := by
  have s : U.regions.symm B = B.property.persistent.region :=
    U.regions.symm_apply_eq.mpr (Subtype.ext (funext B.property.restrict)).symm
  rw [s]
  exact le_antisymm (_root_.le_iInf B.property.persistent.le)
    ((B.property.persistent.le_iff _).mpr (_root_.iInf_le _))

/-- For a fitted union the observable open tests at all stages suffice. -/
theorem open_tests {A D : SigmaSublocale Y} (fit : IsFitted Y) :
    A ≤ D ↔ ∀ i x, directImage (U.inc i) D ≤ openSub x →
      directImage (U.inc i) A ≤ openSub x := by
  refine ⟨fun l i _ e => (U.images_le.mpr l i).trans e,fun h => fit _ _ ?_⟩
  intro u l
  obtain ⟨i,x,rfl⟩ := U.one u
  exact (directImage_le_open_iff _ _ _).mp (h i x ((directImage_le_open_iff _ _ _).mpr l))

end DirectedUnion
end SigmaFrame
end
