/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.CutWidth
import LocaleLean.Integration.MeetGenerators

/-! # Counting relative tests in any chosen meet basis -/

open Cardinal
universe u
namespace Order
variable {L : Type u} [Coframe L] {A B C : L} {κ : Cardinal.{u}} {ι : Type u}

theorem MeetBound.cut (h : MeetBound κ C) {z : Set.Icc A B} (e : z.val = B ⊓ C) :
    MeetBound κ z := by
  rintro S ⟨x,k⟩ d
  have v (y : L) (r : y ∈ lowerBounds (Subtype.val '' S)) : y ≤ C := by
    let w : Set.Icc A B := ⟨A ⊔ y,le_sup_left,sup_le (x.property.1.trans x.property.2)
      ((r (Set.mem_image_of_mem _ k)).trans x.property.2)⟩
    have a : w.val ≤ z.val :=
      d w (fun t b => sup_le t.property.1 (r (Set.mem_image_of_mem _ b)))
    exact le_sup_right.trans (a.trans (e.le.trans inf_le_right))
  obtain ⟨T,l,n,c,p⟩ := h _ (Set.Nonempty.image _ ⟨x,k⟩) v
  choose f i t using fun j : T => l j.property
  have : Nonempty ↥T := n.to_subtype
  refine ⟨Set.range f,?_,Set.range_nonempty _,mk_range_le.trans c,fun y r =>
    show y.val ≤ z.val from e.ge.trans' (le_inf y.property.2 (p y.val ?_))⟩
  · rintro _ ⟨u,rfl⟩
    exact i _
  intro u m
  exact (show y.val ≤ (f ⟨u,m⟩).val from r (Set.mem_range_self _)).trans_eq (t _)

theorem MeetBound.interval (h : MeetBound κ A) (l : A ≤ B) : IntervalBound κ A B :=
  ⟨⟨A,le_rfl,l⟩,rfl,h.cut (inf_eq_right.mpr l).symm⟩

theorem IntervalBound.by_tests (h : IntervalBound κ A B) (f : ι → L)
    (sep : ∀ x, (∀ i, A ≤ f i → x ≤ f i) → x ≤ A) (t : ∃ i, A ≤ f i) :
    ∃ I : Set ι, #I ≤ κ ∧ A = B ⊓ ⨅ i : I, f i := by
  obtain ⟨a,k,s⟩ := h
  have l := k.ge.trans a.property.2
  let S := {z : Set.Icc A B | ∃ i, A ≤ f i ∧ z.val = B ⊓ f i}
  obtain ⟨i,m⟩ := t
  have n : S.Nonempty := ⟨⟨_,le_inf l m,inf_le_left⟩,i,m,rfl⟩
  have d (z : Set.Icc A B) (u : z ∈ lowerBounds S) : z ≤ a := by
    apply le_trans _ (show A ≤ a.val from k.ge)
    apply sep
    intro j q
    let y : Set.Icc A B := ⟨_,le_inf l q,inf_le_left⟩
    exact (show z.val ≤ B ⊓ f j from u (show y ∈ S from ⟨j,q,rfl⟩)).trans inf_le_right
  obtain ⟨T,p,-,c,r⟩ := s _ n d
  choose w o e using fun j : T => p j.property
  let x := B ⊓ ⨅ i : Set.range w, f i
  have v : A ≤ x := le_inf l (le_iInf fun j => by
    obtain ⟨u,d⟩ := j.property
    exact d ▸ o u)
  refine ⟨Set.range w,mk_range_le.trans c,v.antisymm ?_⟩
  let z : Set.Icc A B := ⟨_,v,inf_le_left⟩
  refine (show z.val ≤ a.val from r z ?_).trans_eq k
  intro y q
  change x ≤ y.val
  rw [e ⟨y,q⟩]
  exact inf_le_inf le_rfl (iInf_le _ (⟨_,Set.mem_range_self _⟩ : Set.range w))

theorem IntervalBound.of_tests (a : ℵ₀ ≤ κ) {f : ι → L}
    (m : ∀ i, HasCountableMeetWitness (f i))
    {I : Set ι} (size : #I ≤ κ) (e : A = B ⊓ ⨅ i : I, f i) :
    IntervalBound κ A B := by
  have l := e.le.trans inf_le_left
  let z : Set.Icc A B := ⟨_,le_rfl,l⟩
  let u (i : I) : Set.Icc A B :=
    ⟨_,inf_le_inf le_rfl (iInf_le (fun j : I => f j) i) |>.trans' e.le,inf_le_left⟩
  refine ⟨z,rfl,MeetBound.of_glb (D := Set.range u) a ⟨?_,?_⟩ (mk_range_le.trans size) ?_⟩
  · rintro _ ⟨i,rfl⟩
    exact (u i).property.1
  · intro y h
    exact (le_inf y.property.2 (le_iInf fun i : I =>
      (show y.val ≤ B ⊓ f i from h (Set.mem_range_self i)).trans inf_le_right)).trans e.ge
  · rintro _ ⟨i,rfl⟩
    exact MeetBound.countable.mp ((MeetBound.countable.mpr (m i)).cut rfl)

end Order
