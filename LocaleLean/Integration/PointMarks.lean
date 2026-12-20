/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.SeparateAtoms

/-! # One ideal mark per missing atom

For a complemented test picking out the ith atom, its trace specifies
where this atom is forced. The intersection with that trace must be
principal whenever the atom is absent.
-/

open SigmaValuation
noncomputable section
namespace Order.AtomFamily
open BoundedJoinIdeal
variable {ι L : Type*} [Coframe L] {r : ι → L} {A B : L}
  (b : ComplementedBasis L) (a : ∀ i, IsAtom (r i))
variable {V : ι → L} (f : Independent r) (s : Singles r V)

variable {P : Type*} [PartialOrder P]

def required (J : ι → BoundedJoinIdeal P) (I : BoundedJoinIdeal P) :=
  {i | ¬ ∃ p, principal p = I ⊓ J i}

abbrev Completion (J : ι → BoundedJoinIdeal P) :=
  {z : BoundedJoinIdeal P × Set ι // required J z.1 ⊆ z.2}

def labels (r V : ι → L) (i : ι) := trace (lower r) (V i)

include s in
theorem imposed (I : BoundedJoinIdeal (zeros r)) :
    required (labels r V) I = present r I.realize := by
  ext i
  obtain ⟨⟨W,c⟩,t⟩ := s i
  change (¬ ∃ p, principal p = I ⊓ trace (lower r) (V i)) ↔ r i ≤ I.realize
  rw [← bounded_iff (lower r),realize_inf_trace (lower r) c]
  refine ⟨fun h => by_contra fun n => h (fun j l => ?_),fun l k => k i
    (le_inf l (show i ∈ present r (V i) from t.ge rfl))⟩
  have e : j = i := t.le (show j ∈ present r (V i) from l.trans inf_le_right)
  exact n (e ▸ l.trans inf_le_left)

include b a f s

theorem pair (I : BoundedJoinIdeal (zeros r)) (S : Set ι) :
    (∃ A, read r A = (I,S)) ↔ required (labels r V) I ⊆ S := by
  rw [imposed s]
  constructor
  · rintro ⟨A,k⟩
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj k
    exact (present_coframe a).mono ((gc_realize_trace (lower r)).l_u_le A)
  intro l
  obtain ⟨D,t⟩ := f S
  refine ⟨I.realize ⊔ D,?_⟩
  rw [(read_coframe a).map_sup,t]
  exact Prod.ext ((sup_bot_eq _).trans (realized b a f I)) (sup_eq_right.mpr l)

def restore : L ≃o Completion (labels r V) :=
  OrderIso.ofSurjective (f := {
    toFun A := ⟨read r A,(pair b a f s _ _).mp ⟨A,rfl⟩⟩
    inj' := fun _ _ e => le_antisymm ((read_le b a).mp e.le) ((read_le b a).mp e.ge)
    map_rel_iff' := read_le b a }) (by
      rintro ⟨⟨I,S⟩,k⟩
      obtain ⟨A,h⟩ := (pair b a f s I S).mpr k
      exact ⟨A,Subtype.ext h⟩)

omit f s in
theorem finite_recovery [Finite ι] (m : Function.Injective r) :
    ∃ J : ι → BoundedJoinIdeal (zeros r), Nonempty (L ≃o Completion J) := by
  have e := independent_finite a m
  obtain ⟨V,h⟩ := singles b a e
  exact ⟨_,⟨restore b a e h⟩⟩

end Order.AtomFamily
end
