/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.CountableLabels
import LocaleLean.Integration.PointRecovery
import LocaleLean.Integration.IdealAvoidance

/-! # How countable sets of points close in fitted logics

Their join adds no further points. It may acquire a pointless part.
Independence is equivalent to the absence of such a part in the join.
-/

noncomputable section
namespace CountableRemainder
open Order BoundedJoinIdeal AtomFamily
open SigmaSublocale (kernel IsFitted openSub)
variable {X ι α : Type*} [SigmaFrame X] {p : ι → Point X}
  (h : IsFitted X) (k : Function.Injective p)

theorem kernel_injective : Function.Injective (fun x : Point X => kernel x) := by
  intro x y t
  exact Point.atomEquiv.injective (Subtype.ext t)

include h in
theorem separates {x y : Point X} (n : x ≠ y) : ∃ u, x u ∧ ¬ y u := by
  by_contra! k
  have t := h (kernel x) (kernel y) fun v l =>
    (y.kernel_le_open_iff v).mpr (k v ((x.kernel_le_open_iff v).mp l))
  exact n (kernel_injective (((x.kernel_atom.le_iff.mp t).resolve_left y.kernel_ne_bot).symm))

def pointJoin (p : ι → Point X) (S : Set ι) := ⨆ i : S, kernel (p i)

theorem point_le {i : ι} {S : Set ι} (m : i ∈ S) :
    kernel (p i) ≤ pointJoin p S := le_iSup (fun j : S => kernel (p j)) ⟨i,m⟩

include h in
theorem join_points {S : Set ι} (c : S.Countable) (x : Point X) :
    kernel x ≤ pointJoin p S ↔ x ∈ p '' S := by
  refine ⟨fun l => by_contra fun n => ?_,?_⟩
  · have : Countable S := c.to_subtype
    choose u t w using fun i : S => separates h (x := p i) (y := x)
      (fun e => n ⟨i,i.property,e⟩)
    obtain ⟨v,m,k⟩ := x.kernel.countable_bound (Set.range u) (Set.countable_range u)
      (by rintro _ ⟨i,rfl⟩; exact w i)
    exact m ((x.kernel_le_open_iff _).mp (l.trans (iSup_le fun i =>
      ((p i).kernel_le_open_iff _).mpr ((p i).monotone (k (Set.mem_range_self i)) (t i)))))
  rintro ⟨i,t,rfl⟩
  exact point_le t

def AtomicJoin (p : ι → Point X) :=
  ∀ A ≤ pointJoin p Set.univ, A ≠ ⊥ → ∃ x : Point X, kernel x ≤ A

theorem atomic_of_independent (t : Independent (kernel ∘ p)) : AtomicJoin p := by
  obtain ⟨R,e⟩ := t Set.univ
  obtain ⟨u,v⟩ := Prod.mk.inj e
  have g : pointJoin p Set.univ ≤ R := iSup_le fun i => v.ge (Set.mem_univ i.val)
  intro A l n
  by_contra! m
  let z : zeros (kernel ∘ p) := ⟨A,fun i => m _⟩
  have b : z ∈ (⊥ : BoundedJoinIdeal (zeros (kernel ∘ p))).val :=
    u.le (show z ∈ (trace (lower _) R).val from l.trans g)
  exact n (bot_unique ((mem_bot_iff _).mp b ⟨⊥,fun i k =>
    (p i).kernel_ne_bot (bot_unique k)⟩))

include h k in
theorem independent_iff [Countable ι] :
    Independent (kernel ∘ p) ↔ AtomicJoin p := by
  refine ⟨atomic_of_independent,fun u S => ⟨pointJoin p S,Prod.ext ?_ ?_⟩⟩
  · refine bot_unique (fun z m => (mem_bot_iff _).mpr fun _ => ?_)
    have l : pointJoin p S ≤ pointJoin p Set.univ :=
      iSup_le fun i => point_le (i := i.val) (Set.mem_univ _)
    have w : z.val = ⊥ := by
      by_contra n
      obtain ⟨x,t⟩ := u z.val (le_trans m l) n
      obtain ⟨i,_,rfl⟩ := (join_points h (Set.to_countable S) x).mp (le_trans t m)
      exact z.property i t
    exact w.le.trans bot_le
  refine Set.ext fun i => ⟨fun l => ?_,fun m => point_le m⟩
  obtain ⟨j,t,e⟩ := (join_points (p := p) h (Set.to_countable S) (p i)).mp l
  exact k e ▸ t

end CountableRemainder
end
