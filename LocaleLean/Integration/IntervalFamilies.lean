/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.RelativeIdeals
import LocaleLean.Integration.FirstFailure

/-! # Enlarging the family of relative pieces

Any intermediate relative lower set still gives the whole interval
once a smaller one already gives it by traces. In particular, adding
pieces on which the price stays constant can never spoil this result.
-/

open Order
noncomputable section
namespace Order
variable {L : Type*} [Coframe L] {S T : Set L} {A B : L}

structure IntervalFamily (S : Set L) (A B : L) : Prop where
  inside : S ⊆ Set.Icc A B
  lower : ∀ {x y}, A ≤ x → x ≤ y → y ∈ S → x ∈ S

theorem RelativeParts.family {P : Set L} (l : IsLowerSet P) (A B : L) :
    IntervalFamily (RelativeParts P A B) A B :=
  ⟨fun _ h => h.1,fun a b c => RelativeParts.down l a b c⟩

namespace IntervalFamily
variable (s : IntervalFamily S A B) (t : IntervalFamily T A B) (sub : S ⊆ T)

def trace (s : IntervalFamily S A B) (Z : Set.Icc A B) : BoundedJoinIdeal S := by
  refine ⟨{x | x.val ≤ Z.val},fun _ _ h m => le_trans h m,?_⟩
  intro U k x r
  let y : S := ⟨x.val ⊓ Z.val,s.lower (le_inf (s.inside x.property).1 Z.property.1)
    inf_le_left x.property⟩
  have h : x ≤ y := r.2 fun _ i => le_inf (r.1 i) (k i)
  exact (show x.val ≤ x.val ⊓ Z.val from h).trans inf_le_right

def element (sub : S ⊆ T) (x : S) : T := ⟨_,sub x.property⟩

include s t sub in
theorem preserve (U : Set S) (x : S) (l : IsLUB U x) :
    IsLUB (element sub '' U) (element sub x) := by
  constructor
  · rintro _ ⟨u,h,rfl⟩
    exact l.1 h
  intro y h
  let z : S := ⟨x.val ⊓ y.val,s.lower
    (le_inf (s.inside x.property).1 (t.inside y.property).1) inf_le_left x.property⟩
  have k : x ≤ z := l.2 fun u m => le_inf (l.1 m) (h (Set.mem_image_of_mem _ m))
  exact (show x.val ≤ x.val ⊓ y.val from k).trans inf_le_right

def restrict (s : IntervalFamily S A B) (t : IntervalFamily T A B)
    (sub : S ⊆ T) (I : BoundedJoinIdeal T) : BoundedJoinIdeal S :=
  ⟨element sub ⁻¹' I.val,fun _ _ h a => I.property.1 (show element sub _ ≤ element sub _ from h) a,
    fun _ k x l => I.property.2 _ (Set.image_subset_iff.mpr k) _
      (preserve s t sub _ x l)⟩

variable (e : Set.Icc A B ≃o BoundedJoinIdeal S) (r : ∀ z x, x ∈ (e z).val ↔ x.val ≤ z.val)
include s t sub e r

omit s in
theorem compare (x y : Set.Icc A B) : t.trace x ≤ t.trace y ↔ x ≤ y := by
  refine ⟨fun h => e.le_iff_le.mp ?_,fun l _ m => le_trans m l⟩
  intro a k
  exact (r _ _).mpr (h (show element sub a ∈ (t.trace x).val from (r _ _).mp k))

omit s in
theorem generated (x : T) :
    IsLUB {u : T | u.val ∈ S ∧ u ≤ x} x := by
  refine ⟨fun _ h => h.2,fun y h => ?_⟩
  let a : Set.Icc A B := ⟨_,t.inside x.property⟩
  let b : Set.Icc A B := ⟨_,t.inside y.property⟩
  suffices e a ≤ e b from e.le_iff_le.mp this
  intro u k
  exact (r _ _).mpr (h (show element sub u ∈ {v : T | v.val ∈ S ∧ v ≤ x} from
    ⟨u.property,(r _ _).mp k⟩))

theorem onto (I : BoundedJoinIdeal T) : ∃ x, t.trace x = I := by
  let x := e.symm (restrict s t sub I)
  have k (p : S) : element sub p ∈ I.val ↔ p.val ≤ x.val := by
    rw [← r]
    unfold x
    rw [e.apply_symm_apply]
    rfl
  refine ⟨x,Subtype.ext (Set.ext fun z => ?_)⟩
  constructor
  · intro h
    apply I.property.2 _ _ _ (generated t sub e r z)
    rintro u ⟨p,l⟩
    exact (k ⟨u.val,p⟩).mpr (le_trans l h)
  intro h
  let y : Set.Icc A B := ⟨_,t.inside z.property⟩
  suffices e y ≤ e x from e.le_iff_le.mp this
  intro p a
  exact (r _ _).mpr ((k p).mp (I.property.1
    (show element sub p ≤ z from (r _ _).mp a) h))

def enlarge (s : IntervalFamily S A B) (t : IntervalFamily T A B)
    (sub : S ⊆ T) (e : Set.Icc A B ≃o BoundedJoinIdeal S)
    (r : ∀ z x, x ∈ (e z).val ↔ x.val ≤ z.val) :
    Set.Icc A B ≃o BoundedJoinIdeal T :=
  OrderIso.ofSurjective (OrderEmbedding.ofMapLEIff t.trace (compare t sub e r)) (onto s t sub e r)

end IntervalFamily
end Order
end
