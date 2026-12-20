/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.PartitionAtoms

/-! # Transporting a partition presentation

A change of labels accompanied by a bijection of old points gives an
isomorphism whenever the assignment commutes off a countable set.
The isomorphism carries the specified points and pieces.
-/

open LocaleLean.Integration SigmaValuation SigmaCompleteLattice
open Order AtomFamily
open SigmaSublocale (openSub kernel)
open scoped ENNReal
noncomputable section
namespace CountableRemainder.PartitionEvents
variable {α ι : Type*} (u : α → ι)
variable {β κ : Type*} (v : β → κ) (e : α ≃ β) (j : ι ≃ κ)

def Agrees := {x | v (e x) ≠ j (u x)}.Countable

theorem reverse (t : Agrees u v e j) : Agrees v u e.symm j.symm := by
  apply (Set.Countable.image t e).mono
  intro y h
  obtain ⟨x,rfl⟩ := e.surjective y
  refine ⟨x,fun n => h ?_,rfl⟩
  rw [e.symm_apply_apply,n,j.symm_apply_apply]

theorem sends (t : Agrees u v e j) (z : ClosedPairs (fibers u)) :
    ∀ i ∉ j '' z.val.2, (e '' z.val.1 ∩ fibers v i).Countable := by
  intro i
  obtain ⟨k,rfl⟩ := j.surjective i
  intro n
  have c := z.property k (fun m => n (Set.mem_image_of_mem j m))
  refine ((c.union t).image e).mono ?_
  rintro y ⟨⟨x,m,rfl⟩,l⟩
  refine ⟨x,or_iff_not_imp_right.mpr (fun h => ⟨m,?_⟩),rfl⟩
  exact j.injective ((not_not.mp h).symm.trans l)

def renameClosed (t : Agrees u v e j) : ClosedPairs (fibers u) ≃o ClosedPairs (fibers v) where
  toFun z := ⟨(e '' z.val.1,j '' z.val.2),sends u v e j t z⟩
  invFun z := ⟨(e.symm '' z.val.1,j.symm '' z.val.2),sends _ _ _ _ (reverse u v e j t) z⟩
  left_inv z := Subtype.ext (by simp)
  right_inv z := Subtype.ext (by simp)
  map_rel_iff' := and_congr (Set.image_subset_image_iff e.injective)
    (Set.image_subset_image_iff j.injective)

variable [Countable ι] [Countable κ]

def move (t : Agrees u v e j) : Region u ≃o Region v :=
  (regions u).trans ((renameClosed u v e j t).trans (regions v).symm)

theorem move_coordinates (t : Agrees u v e j) (A : Region u) :
    (regions v (move u v e j t A)).val =
      (e '' (regions u A).val.1,j '' (regions u A).val.2) := by
  rw [move,OrderIso.trans_apply,OrderIso.trans_apply,OrderIso.apply_symm_apply]
  rfl

theorem move_old (t : Agrees u v e j) (x : α) :
    move u v e j t (oldPoint u x) = oldPoint v (e x) := by
  apply (regions v).injective
  apply Subtype.ext
  rw [move_coordinates,oldPoint,oldPoint,dot,dot,small,small]
  exact Prod.ext Set.image_singleton (Set.image_empty _)

theorem move_new (t : Agrees u v e j) (i : ι) :
    move u v e j t (point u i) = point v (j i) := by
  apply (regions v).injective
  apply Subtype.ext
  rw [move_coordinates,points,points]
  exact Prod.ext (Set.image_empty _) Set.image_singleton

theorem move_pieces (t : Agrees u v e j) (S : Small α) :
    move u v e j t (pieces u S).val = (pieces v (rename e S)).val := by
  apply (regions v).injective
  apply Subtype.ext
  change (regions v (move u v e j t (openSub (test u S)))).val =
    (regions v (openSub (test v (rename e S)))).val
  rw [move_coordinates,small,small]
  exact Prod.ext rfl (Set.image_empty _)

end CountableRemainder.PartitionEvents
end
