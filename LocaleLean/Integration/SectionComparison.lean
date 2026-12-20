/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.StageOrders
import LocaleLean.Integration.UnionRegions

/-! # Reading coherent direct images using only the pullbacks

Any isomorphic models of the stage orders can be used. Equality of
left adjoint images is expressed by their upper bounds.
-/

open Order
open SigmaSublocale
open SigmaCompleteLattice
noncomputable section
namespace SigmaFrame
variable {ι : Type*} [Preorder ι] {X : ι → Type*} [∀ i, SigmaFrame (X i)]
  {Y Z : Type*} [SigmaFrame Y] [SigmaFrame Z]
namespace DirectedUnion
variable (U : DirectedUnion X Y) {i j k : ι}

variable {P : ι → Type*} [∀ i, PartialOrder (P i)] (e : ∀ i, SigmaSublocale (X i) ≃o P i)
  (t : ∀ i j, i ≤ j → P i → P j)
  (a : ∀ i j (h : i ≤ j) A, t i j h (e i A) = e j (pullback (U.step h) A))

include a in
theorem sections_iff (B : ∀ i, SigmaSublocale (X i)) :
    U.Coherent B ↔ ∀ i j (h : i ≤ j) x, e i (B i) ≤ x ↔ e j (B j) ≤ t i j h x := by
  constructor
  · intro k i j h x
    obtain ⟨A,rfl⟩ := (e i).surjective x
    rw [a,OrderIso.le_iff_le,OrderIso.le_iff_le,← k h,gc_directImage_pullback]
  intro k i j h
  have c (x : SigmaSublocale (X i)) :
      B i ≤ x ↔ directImage (U.step h) (B j) ≤ x := by
    have z := k i j h (e i x)
    rw [a,OrderIso.le_iff_le,OrderIso.le_iff_le] at z
    exact z.trans (gc_directImage_pullback _ _ _).symm
  exact le_antisymm ((c _).mp le_rfl) ((c _).mpr le_rfl)

def sectionsModel : U.Sections ≃o CompatibleSections t where
  toFun B := ⟨fun i => e i (B.val i),(U.sections_iff e t a _).mp B.property⟩
  invFun C := ⟨fun i => (e i).symm (C.val i),
    (U.sections_iff e t a _).mpr (by simpa only [OrderIso.apply_symm_apply] using C.property)⟩
  left_inv B := Subtype.ext (funext fun i => (e i).symm_apply_apply _)
  right_inv C := Subtype.ext (funext fun i => (e i).apply_symm_apply _)
  map_rel_iff' := by
    intro B C
    exact ⟨fun h i => (e i).le_iff_le.mp (h i),fun h i => (e i).monotone (h i)⟩

def model : SigmaSublocale Y ≃o CompatibleSections t :=
  U.regions.trans (U.sectionsModel e t a)

theorem model_apply (A : SigmaSublocale Y) (i : ι) :
    (U.model e t a A).val i = e i (directImage (U.inc i) A) := rfl

end DirectedUnion
end SigmaFrame
end
