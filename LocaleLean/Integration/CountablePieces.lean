/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.PartitionRealization
import LocaleLean.Integration.ClosedPoints

/-! # Adding one point to the order of countable subsets

This is the one-label instance of the partition theorem. The size
of the old set decides complementation of the additional atom.
-/

open LocaleLean.Integration SigmaValuation SigmaCompleteLattice
open SigmaSublocale (openSub kernel)
open scoped ENNReal
noncomputable section
namespace CountableRemainder
variable {α β : Type*}

def constant (α : Type*) (_ : α) := ()
abbrev Logic (α : Type*) := PartitionEvents.Logic (constant α)
abbrev Region (α : Type*) := SigmaSublocale (Logic α)
abbrev added (α : Type*) := PartitionEvents.added (constant α) ()
def law (α : Type*) := dirac (added α)
def tip (α : Type*) := kernel (added α)

theorem fit (α : Type*) : SigmaSublocale.IsFitted (Logic α) :=
  PartitionEvents.fitted (constant α)
theorem boolean (α : Type*) : ComplementedLattice (Logic α) :=
  PartitionEvents.boolean (constant α)

variable {A : Region α}

theorem misses_tip : A ∈ (law α).nullPieces ↔ ¬ tip α ≤ A := by
  change A ∈ (dirac _).nullPieces ↔ _
  rw [Point.dirac_ordinary,Point.closed_of_fitted (fit α),Order.BoundedJoinIdeal.avoids_iff
    (Point.kernel_atom _)]
  rfl

theorem tip_atom (α : Type*) : IsAtom (tip α) := Point.kernel_atom _

theorem single_zero :
    A ∈ (law α).nullPieces ↔ A ∈ Order.AtomFamily.zeros (PartitionEvents.point (constant α)) :=
  misses_tip.trans ⟨fun h _ => h,fun h => h ()⟩

def pieces (α : Type*) : Small α ≃o ↥(law α).nullPieces :=
  (PartitionEvents.pieces (constant α)).trans
    (Set.orderIsoOfEq _ _ (Set.ext fun _ => single_zero.symm))

theorem only_tip (a : IsAtom A) (h : ¬ IsComplemented A) : A = tip α := by
  by_contra n
  have t := single_zero.mp (misses_tip.mpr fun m => n
    (((a.le_iff.mp m).resolve_left (tip_atom α).ne_bot).symm))
  obtain ⟨S,rfl⟩ := (PartitionEvents.zero_iff _).mp t
  exact h ⟨_,openSub_isCompl_closedSub _⟩

theorem tip_not_complemented (α : Type*) [Uncountable α] : ¬ IsComplemented (tip α) := by
  rintro ⟨B,c⟩
  obtain ⟨S,e⟩ := (pieces α).surjective ⟨B,misses_tip.mpr fun l => (tip_atom α).ne_bot
    (c.disjoint.eq_bot_of_le l)⟩
  apply Set.not_countable_univ (α := α)
  apply S.property.mono
  intro x _
  have d := ((tip_atom α).not_le_iff_disjoint.mp
    (misses_tip.mp (pieces α (one x)).property)).symm
  apply Set.singleton_subset_iff.mp
  change one x ≤ S
  rw [← (pieces α).le_iff_le,e]
  exact c.le_right_iff.mpr d

end CountableRemainder
end
