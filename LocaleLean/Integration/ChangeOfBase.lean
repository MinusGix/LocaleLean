/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.StackMarkings

/-! # Relabelling the source lattice does not change the image marking -/

open Order LocaleLean.Integration
noncomputable section
namespace Order
variable {L M : Type*} [Coframe L] [Coframe M] {A B : L} {F : L → M}
namespace IntervalWitness
variable (e : Set.Icc A ⊤ ≃o M) (b : ComplementedBasis L)
  (j : Frame.IsLindelof Lᵒᵈ) (r : IsRare A)
local notation "q" => quotient (le_top (a := A)) e
local notation "h" => coframe (le_top (a := A)) e
variable {N : Type*} [Coframe N] (f : L ≃o N)

def move : Set.Icc (f A) ⊤ ≃o Set.Icc A ⊤ where
  toFun z := ⟨_,f.le_symm_apply.mpr z.property.1,le_top⟩
  invFun z := ⟨_,f.monotone z.property.1,le_top⟩
  left_inv _ := Subtype.ext (f.apply_symm_apply _)
  right_inv _ := Subtype.ext (f.symm_apply_apply _)
  map_rel_iff' := f.symm.le_iff_le

def changeBase : Set.Icc (f A) ⊤ ≃o M := (move f).trans e

theorem changeBase_apply (x : L) : quotient le_top (changeBase e f) (f x) = q x := by
  change e (move f (intervalProjection le_top (f x))) = e _
  apply congrArg e
  apply Subtype.ext
  change f.symm (f A ⊔ f x ⊓ ⊤) = A ⊔ x ⊓ ⊤
  rw [inf_top_eq,inf_top_eq,← f.map_sup,f.symm_apply_apply]

theorem decisions_changeBase : decisions (changeBase e f) = decisions e := by
  apply Set.Subset.antisymm
  · rintro _ ⟨c,rfl⟩
    refine ⟨(IsCoframeMap.of_iso f.symm).clopens c,Clopen.ext ?_⟩
    have t := changeBase_apply e f (f.symm c.elt)
    rw [f.apply_symm_apply] at t
    exact t.symm
  rintro _ ⟨c,rfl⟩
  exact ⟨(IsCoframeMap.of_iso f).clopens c,Clopen.ext (changeBase_apply e f c.elt)⟩

end IntervalWitness
end Order
end
