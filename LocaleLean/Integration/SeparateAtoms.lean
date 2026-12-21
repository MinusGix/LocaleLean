/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.MissingPoints

/-! # Missing atoms separated by complemented tests

If every selection of the missing atoms occurs on a region containing
no nonzero old piece, complemented tests single out the points and
the ideal trace is surjective. Every finite set of atoms qualifies.
-/

open SigmaValuation
noncomputable section
namespace Order.AtomFamily
open BoundedJoinIdeal
variable {ι L : Type*} [Coframe L] {r : ι → L} {A B : L}
  (b : ComplementedBasis L) (a : ∀ i, IsAtom (r i))

/-- Adding any selection of these atoms adds no old piece and no other atom. -/
def Independent (r : ι → L) :=
  ∀ S : Set ι, ∃ A, read r A = (⊥,S)

def Singles (r : ι → L) (V : ι → L) :=
  ∀ i, IsComplemented (V i) ∧ present r (V i) = {i}

variable (m : Function.Injective r)
include a

theorem trace_empty (i : ι) : trace (lower r) (r i) = ⊥ := by
  refine bot_unique fun x t => (mem_bot_iff _).mpr fun _ => ?_
  exact ((a i).le_iff.mp t).resolve_right (fun e => x.property i e.ge) |>.le.trans bot_le

include m in
theorem present_self (i : ι) : present r (r i) = {i} := by
  refine Set.ext fun j => ⟨fun t => m (((a i).le_iff.mp t).resolve_left (a j).ne_bot),?_⟩
  rintro (rfl : j = i)
  exact le_rfl

include m in
theorem independent_finite [Finite ι] : Independent r := by
  intro S
  induction S, Set.toFinite S using Set.Finite.induction_on with
  | empty => exact ⟨⊥,(read_coframe a).map_bot⟩
  | @insert i S _ _ ih =>
    obtain ⟨A,e⟩ := ih
    have t : read r (r i) = (⊥,{i}) := Prod.ext (trace_empty a i) (present_self a m i)
    refine ⟨r i ⊔ A,?_⟩
    rw [(read_coframe a).map_sup,t,e]
    exact Prod.ext (bot_sup_eq _) Set.singleton_union

include b
theorem singles (f : Independent r) : ∃ V, Singles r V := by
  have h (i : ι) : ∃ V, IsComplemented V ∧ present r V = {i} := by
    obtain ⟨A,e⟩ := f {i}ᶜ
    have t : present r A = {i}ᶜ := congrArg Prod.snd e
    have n : ¬ r i ≤ A := by rw [← mem_present,t]; simp
    obtain ⟨W,⟨V,c⟩,l,k⟩ : ∃ W, IsComplemented W ∧ A ≤ W ∧ ¬ r i ≤ W := by
      by_contra! g
      exact n (b _ _ g)
    refine ⟨V,⟨_,c.symm⟩,Set.ext fun j => ⟨fun m => ?_,?_⟩⟩
    · exact by_contra fun u => (a j).ne_bot (bot_unique
        (c.disjoint ((show r j ≤ A from t.ge u).trans l) m))
    rintro (rfl : j = i)
    exact c.le_right_iff.mpr ((a _).not_le_iff_disjoint.mp k)
  choose V c t using h
  exact ⟨V,fun i => ⟨c i,t i⟩⟩

theorem realized (f : Independent r) (I : BoundedJoinIdeal (zeros r)) :
    trace (lower r) I.realize = I := by
  obtain ⟨R,e⟩ := f Set.univ
  have t : trace (lower r) R = ⊥ := congrArg Prod.fst e
  have l (i) : r i ≤ R := (show present r R = Set.univ from congrArg Prod.snd e).ge
    (Set.mem_univ i)
  have p : Residual (zeros r) R := by
    intro A h
    apply b
    rintro V ⟨W,c⟩ k
    exact h V W c (fun i u => (a i).ne_bot (bot_unique
      (c.disjoint ((l i).trans k) u)))
  refine le_antisymm ((check_ideal (lower r) b p I).mpr ?_)
    ((gc_realize_trace (lower r)).le_u_l I)
  exact ((trace_coframe (lower r)).mono inf_le_right).trans (t.le.trans bot_le)

end Order.AtomFamily
end
