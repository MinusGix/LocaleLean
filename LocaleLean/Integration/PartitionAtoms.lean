/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.PartitionRealization

/-! # Atoms and the sizes of the blocks

All old atoms are complemented. The ith new atom is complemented
precisely for a countable block. The zero pieces join to top precisely
when all blocks are uncountable.
-/

open LocaleLean.Integration SigmaValuation SigmaCompleteLattice
open Order AtomFamily
open SigmaSublocale (openSub kernel)
open scoped ENNReal
noncomputable section
namespace CountableRemainder.PartitionEvents
variable {α ι : Type*} (u : α → ι)
variable [Countable ι] {A : Region u} {i j : ι} {x y : α}

abbrev oldPoint (x : α) := openSub (dot u x)

theorem old_min (x) : IsAtom (oldPoint u x) := old_atom (atoms u) (pieces u) x

omit [Countable ι] in
theorem old_clopen (x) : IsComplemented (oldPoint u x) :=
  ⟨_,openSub_isCompl_closedSub _⟩

omit [Countable ι] in
theorem old_test (x : α) (U : Logic u) : oldPoint u x ≤ openSub U ↔ Sum.inl x ∈ U.val := by
  rw [oldPoint,dot_region]
  exact (eval u _).kernel_le_open_iff _

omit [Countable ι] in
theorem point_test (i : ι) (U : Logic u) : point u i ≤ openSub U ↔ Sum.inr i ∈ U.val :=
  (added u i).kernel_le_open_iff _

omit [Countable ι] in
theorem old_injective : Function.Injective (oldPoint u) :=
  fun x y h => (show x ∈ ({y} : Set α) from (dot_le u (S := one y)).mp h.le)

omit [Countable ι] in
theorem point_injective : Function.Injective (point u) :=
  fun _ _ h => injective u (kernel_injective h)

theorem atom_cases (a : IsAtom A) :
    (∃ x, oldPoint u x = A) ∨ ∃ i, point u i = A := by
  by_cases h : A ∈ zeros (point u)
  · obtain ⟨S,e⟩ := (pieces u).surjective ⟨A,h⟩
    have t : (pieces u S).val = A := congrArg Subtype.val e
    obtain ⟨x,k⟩ := Set.nonempty_iff_ne_empty.mpr fun z => a.ne_bot
      (t.symm.trans ((small_empty (atoms u) (pieces u) S).mpr z))
    exact Or.inl ⟨x,(a.le_iff.mp (((point_order (pieces u) x S).mpr k).trans_eq t)).resolve_left
      (old_min u x).ne_bot⟩
  obtain ⟨i,m⟩ := not_forall_not.mp h
  exact Or.inr ⟨_,(a.le_iff.mp m).resolve_left (atoms u i).ne_bot⟩

theorem new_clopen (i) : IsComplemented (point u i) ↔ (fibers u i).Countable := by
  rw [SigmaSublocale.boolean_open (boolean u)]
  constructor
  · rintro ⟨U,t⟩
    obtain ⟨S,c,k⟩ := U.property.1
    have m : Sum.inr i ∈ U.val := (point_test u i U).mp t.ge
    refine c.mono fun x l => by_contra fun n => ?_
    have a : Sum.inr (u x) ∈ U.val := (show u x = i from l).symm ▸ m
    have z := ((old_test u x U).mpr ((k x n).mpr a)).trans t.le
    exact test_zero u (one x) i (((atoms u i).le_iff.mp z).resolve_left (old_min u x).ne_bot).ge
  intro c
  let U : Logic u := @ActualEvents.test _ (measurable u) (measure u)
    {Sum.inr i} ⟨_,c,fun x n => iff_of_false (by simp)
      (fun k => n (Sum.inr.inj (show Sum.inr (u x) = (Sum.inr i : α ⊕ ι) from k)))⟩
  refine ⟨U,?_⟩
  apply (regions u).injective
  apply Subtype.ext
  rw [points,read_region]
  refine Prod.ext (Set.eq_empty_of_forall_notMem fun x m => ?_) (Set.ext fun j => ?_)
  · have k := (old_test u x U).mp ((old_mem (pieces u) _).mp m)
    exact Sum.inl_ne_inr k
  exact (point_test u j U).trans (show Sum.inr j = (Sum.inr i : α ⊕ ι) ↔ j = i from
    (Sum.inr.injEq _ _).to_iff)

def Large := ∀ i, ¬ (fibers u i).Countable

theorem is_old (h : Large u) :
    (∃ x, oldPoint u x = A) ↔ IsAtom A ∧ IsComplemented A := by
  refine ⟨by rintro ⟨x,rfl⟩; exact ⟨old_min u x,old_clopen u x⟩,
    fun k => (atom_cases u k.1).resolve_right ?_⟩
  rintro ⟨i,rfl⟩
  exact h i ((new_clopen u i).mp k.2)

theorem is_new (h : Large u) :
    (∃ i, point u i = A) ↔ IsAtom A ∧ ¬ IsComplemented A := by
  refine ⟨?_,fun k => (atom_cases u k.1).resolve_left (fun m => k.2 ((is_old u h).mp m).2)⟩
  rintro ⟨i,rfl⟩
  exact ⟨atoms u i,fun c => h i ((new_clopen u i).mp c)⟩

theorem cover_iff : sSup (zeros (point u)) = ⊤ ↔ Large u := by
  refine ⟨fun m i c => ?_,fun h => ?_⟩
  · obtain ⟨D,j⟩ := (new_clopen u i).mpr c
    have l : sSup (zeros (point u)) ≤ D := sSup_le fun B k =>
      j.le_right_iff.mpr (((atoms u i).not_le_iff_disjoint.mp (k i)).symm)
    exact (atoms u i).ne_bot (j.disjoint.eq_bot_of_le (le_top.trans (m.ge.trans l)))
  let A := sSup (zeros (point u))
  have t (x) : oldPoint u x ≤ A := le_sSup (test_zero u (one x))
  have y (i) : point u i ≤ A := by
    by_contra n
    have z : (oldSet (pieces u) A ∩ fibers u i).Countable := (regions u A).property i n
    have incl : fibers u i ⊆ oldSet (pieces u) A ∩ fibers u i :=
      Set.subset_inter (fun x _ => (old_mem (pieces u) x).mpr (t x)) (Set.Subset.refl _)
    exact h i (Set.Countable.mono incl z)
  apply top_unique
  apply (order_iff (basis_regions _) (atoms u) (pieces u)).mp
  exact ⟨fun x _ => (old_mem (pieces u) x).mpr (t x),fun i _ => y i⟩

end CountableRemainder.PartitionEvents
end
