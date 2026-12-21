/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.BlockPermutations

/-! # Unmarked isomorphisms when all blocks are uncountable

Both the old points and the labels are intrinsic in this case. An
isomorphism consists exactly of bijections of these two sets which
respect the assignment outside a countable exceptional set.
-/

open LocaleLean.Integration SigmaValuation SigmaCompleteLattice
open Order AtomFamily
open SigmaSublocale (openSub kernel)
open scoped ENNReal
noncomputable section
namespace CountableRemainder.PartitionEvents
variable {α ι : Type*} (u : α → ι)
variable {β κ : Type*} (v : β → κ) (e : α ≃ β) (j : ι ≃ κ)
variable [Countable ι] [Countable κ] (h : Large u) (k : Large v)
  (H : Region u ≃o Region v)

private theorem rename_points {D E L M : Type*} {p : D → L} {q : E → M}
    (a : Function.Injective p) (b : Function.Injective q)
    (F : L ≃ M) (t : ∀ x, (∃ d, p d = x) ↔ ∃ f, q f = F x) :
    ∃ g : D ≃ E, ∀ i, F (p i) = q (g i) := by
  choose m w using fun i => (t _).mp ⟨i,rfl⟩
  have z : Function.Bijective m := by
    refine ⟨fun i j l => a (F.injective
      ((w i).symm.trans ((congrArg q l).trans (w j)))),fun y => ?_⟩
    obtain ⟨x,k⟩ := F.surjective (q y)
    obtain ⟨i,rfl⟩ := (t x).mpr ⟨y,k.symm⟩
    exact ⟨i,b ((w i).trans k)⟩
  exact ⟨Equiv.ofBijective m z,fun i => (w i).symm⟩

omit [Countable ι] [Countable κ] in
theorem complemented_map (A : Region u) : IsComplemented (H A) ↔ IsComplemented A := by
  constructor
  · rintro ⟨B,t⟩
    obtain ⟨C,rfl⟩ := H.surjective B
    exact ⟨_,H.isCompl_iff.mpr t⟩
  rintro ⟨B,t⟩
  exact ⟨_,H.isCompl_iff.mp t⟩

include h k in
theorem old_action : ∃ g : α ≃ β, ∀ x, H (oldPoint u x) = oldPoint v (g x) := by
  apply rename_points (old_injective u) (old_injective v) H.toEquiv
  intro A
  change _ ↔ ∃ y, oldPoint v y = H A
  rw [is_old u h,is_old v k,complemented_map,H.isAtom_iff]

include h k in
theorem new_action : ∃ g : ι ≃ κ, ∀ i, H (point u i) = point v (g i) := by
  apply rename_points (point_injective u) (point_injective v) H.toEquiv
  intro A
  change _ ↔ ∃ y, point v y = H A
  rw [is_new u h,is_new v k,complemented_map,H.isAtom_iff]

omit [Countable κ] in
theorem agrees (p : ∀ x, H (oldPoint u x) = oldPoint v (e x))
    (q : ∀ i, H (point u i) = point v (j i)) : Agrees u v e j := by
  have r (i : ι) : ∃ S : Set β, S.Countable ∧
      ∀ x : α, e x ∉ S → u x = i → v (e x) = j i := by
    have c : IsComplemented (H (cut u i)) :=
      (complemented_map u v H _).mpr (single u i).1
    obtain ⟨U,d⟩ := (SigmaSublocale.boolean_open (boolean v)).mp c
    obtain ⟨S,b,l⟩ := U.property.1
    refine ⟨S,b,fun x n t => ?_⟩
    have m : Sum.inl (e x) ∈ U.val := by
      rw [← old_test,d,← p,H.le_iff_le,cut,old_test]
      exact t
    have w := (point_test v (v (e x)) U).mpr ((l _ n).mp m)
    obtain ⟨z,a⟩ := j.surjective (v (e x))
    rw [d,← a,← q,H.le_iff_le] at w
    exact a.symm.trans (congrArg j (show z = i from (single u i).2.le w))
  choose S c m using r
  apply ((Set.countable_iUnion c).preimage e.injective).mono
  intro x t
  exact Set.mem_iUnion.mpr ⟨u x,by_contra fun n => t (m _ _ n rfl)⟩

include h k in
theorem isomorphic_iff :
    Nonempty (Region u ≃o Region v) ↔ ∃ e j, Agrees u v e j := by
  refine ⟨?_,fun ⟨e,j,t⟩ => ⟨move _ _ _ _ t⟩⟩
  rintro ⟨H⟩
  obtain ⟨e,p⟩ := old_action u v h k H
  obtain ⟨j,q⟩ := new_action u v h k H
  exact ⟨_,_,agrees u v e j H p q⟩

end CountableRemainder.PartitionEvents
end
