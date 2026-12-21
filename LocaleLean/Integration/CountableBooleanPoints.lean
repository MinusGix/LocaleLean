/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.CountablePointClosure
import LocaleLean.Integration.BooleanPieces

/-! # Countably many points on an arbitrary Boolean σ-frame

Every region missing the family lies in a single open missing all of it.
In particular its join of point regions contains no new nonempty part
that avoids all the points.
-/

noncomputable section
namespace CountableRemainder
open Order BoundedJoinIdeal AtomFamily
open SigmaSublocale (kernel IsFitted openSub)
variable {X ι α : Type*} [SigmaFrame X] {p : ι → Point X}
  (h : IsFitted X) (k : Function.Injective p)
open SigmaSublocale (closedSub openSub_eq_closedSub)
variable (c : ComplementedLattice X) [Countable ι] {A : SigmaSublocale X}

include c

theorem envelope : A ∈ zeros (kernel ∘ p) ↔
    ∃ u : X, A ≤ openSub u ∧ ∀ i, ¬ p i u := by
  refine ⟨fun t => ?_,?_⟩
  · have choose_open (i : ι) : ∃ v ∈ generalizedClosedStar A, p i v := by
      have n : ¬ kernel (p i) ≤ A := t i
      rw [← SigmaSublocale.boolean_closed c A] at n
      by_contra! k
      apply n
      refine le_generalizedClosed fun v m => (closedSub_isCompl_openSub v).le_left_iff.mpr ?_
      exact (p i).kernel_atom.not_le_iff_disjoint.mp fun l =>
        k v m (((p i).kernel_le_open_iff v).mp l)
    choose v d y using choose_open
    obtain ⟨w,m,l⟩ := (generalizedClosedStar A).countable_bound
      (Set.range v) (Set.countable_range v) (by rintro _ ⟨i,rfl⟩; exact d i)
    obtain ⟨u,j⟩ := c.exists_isCompl w
    have t : A ≤ closedSub w := (le_generalizedClosed_generalizedClosedStar A).trans
      (generalizedClosed_le_closedSub m)
    refine ⟨u,t.trans_eq (openSub_eq_closedSub j.symm).symm,fun i a => ?_⟩
    have h : p i w := (p i).monotone (l (Set.mem_range_self i)) (y i)
    have z : p i (w ⊓ u) := by rw [(p i).map_inf]; exact ⟨h,a⟩
    rw [j.inf_eq_bot,(p i).map_bot] at z
    exact z
  rintro ⟨u,l,t⟩ i m
  exact t i (((p i).kernel_le_open_iff u).mp (le_trans m l))

theorem independent (k : Function.Injective p) :
    Independent (kernel ∘ p) := by
  refine (independent_iff (LocaleLean.Integration.Conditioning.fitted_boolean c) k).mpr ?_
  intro A l n
  by_contra! k
  obtain ⟨u,m,t⟩ := (envelope (p := p) c (A := A)).mp fun i => k _
  have h : pointJoin p Set.univ ≤ closedSub u := by
    refine iSup_le fun i => (openSub_isCompl_closedSub u).le_right_iff.mpr ?_
    exact (p i).kernel_atom.not_le_iff_disjoint.mp fun j =>
      t i (((p i).kernel_le_open_iff u).mp j)
  exact n (bot_unique ((openSub_isCompl_closedSub u).disjoint m (l.trans h)))

end CountableRemainder
end
