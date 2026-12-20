/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.IntervalTestSize

/-! # Changing the endpoints in cardinal tests

The test number at a point of an interval only depends on its upper
endpoint. Changing that endpoint costs at most its own test number.
-/

open Cardinal
universe u
namespace Order
variable {L : Type u} [Coframe L] {A B C : L} {κ : Cardinal.{u}} {ι : Type u}
namespace MeetBound

theorem iic_iff (x : Set.Icc A B) :
    MeetBound κ x ↔ MeetBound κ (⟨_,x.property.2⟩ : Set.Iic B) := by
  constructor
  · intro h S n d
    have : Nonempty ↥S := n.to_subtype
    let f (s : S) : Set.Icc A B := ⟨A ⊔ s.val.val,le_sup_left,
      sup_le (x.property.1.trans x.property.2) s.val.property⟩
    have k (y : Set.Icc A B) (l : ∀ s, y ≤ f s) : y ≤ x := by
      have p : (⨅ s : S, s.val.val) ≤ B :=
        (iInf_le _ (Classical.arbitrary S)).trans (Classical.arbitrary S).val.property
      have w : (⨅ s : S, s.val.val) ≤ x.val := d ⟨_,p⟩ (fun u a =>
        iInf_le (fun s : S => s.val.val) (⟨u,a⟩ : S))
      have v : y.val ≤ A ⊔ ⨅ s : S, s.val.val := by
        rw [sup_iInf_eq]
        exact le_iInf fun i => l i
      exact v.trans (sup_le x.property.1 w)
    obtain ⟨T,t,c,o⟩ := h.indexed f k
    refine ⟨Subtype.val '' T,by rintro _ ⟨s,_,rfl⟩; exact s.property,t.image _,
      mk_image_le.trans c,fun y m => ?_⟩
    let z : Set.Icc A B := ⟨A ⊔ y.val,le_sup_left,
      sup_le (x.property.1.trans x.property.2) y.property⟩
    have u : z ≤ x := o z fun j a => sup_le_sup le_rfl (m (Set.mem_image_of_mem _ a))
    change y.val ≤ x.val
    exact le_sup_right.trans (show A ⊔ y.val ≤ x.val from u)
  intro h S n d
  have : Nonempty ↥S := n.to_subtype
  let f (s : S) : Set.Iic B := ⟨_,s.val.property.2⟩
  have k (y : Set.Iic B) (l : ∀ s, y ≤ f s) : y.val ≤ x.val := by
    let v : Set.Icc A B :=
      ⟨A ⊔ y.val,le_sup_left,sup_le (x.property.1.trans x.property.2) y.property⟩
    have a : v ≤ x := d v (fun u m => sup_le u.property.1 (l ⟨u,m⟩))
    exact le_sup_right.trans (show A ⊔ y.val ≤ x.val from a)
  obtain ⟨T,t,c,o⟩ := h.indexed f k
  exact ⟨Subtype.val '' T,by rintro _ ⟨s,_,rfl⟩; exact s.property,t.image _,
    mk_image_le.trans c,fun y m => o ⟨_,y.property.2⟩ fun _ a => m (Set.mem_image_of_mem _ a)⟩

theorem trans (h : MeetBound κ B) (g : IntervalBound κ A B) (a : ℵ₀ ≤ κ) :
    MeetBound κ A := by
  obtain ⟨x,e,k⟩ := g
  have l := e.ge.trans x.property.2
  intro S n d
  have : Nonempty ↥S := n.to_subtype
  obtain ⟨T,t,o,c,v⟩ := h S n fun y w => (d _ w).trans l
  let f (s : S) : Set.Iic B := ⟨B ⊓ s.val,inf_le_left⟩
  have p (y : Set.Iic B) (m : ∀ s, y ≤ f s) : y.val ≤ x.val :=
    (d _ (fun u w => (show y.val ≤ B ⊓ u from m ⟨u,w⟩).trans inf_le_right)).trans e.ge
  obtain ⟨U,_,z,j⟩ := ((iic_iff x).mp k).indexed f p
  refine ⟨T ∪ Subtype.val '' U,Set.union_subset t ?_,o.mono Set.subset_union_left,
    (mk_union_le _ _).trans ((add_le_add c (mk_image_le.trans z)).trans_eq (add_eq_self a)),?_⟩
  · rintro _ ⟨s,_,rfl⟩
    exact s.property
  intro y w
  have u := v y fun _ m => w (Or.inl m)
  have r := j ⟨_,u⟩ fun _ m => le_inf u (w (Or.inr (Set.mem_image_of_mem _ m)))
  exact (show y ≤ x.val from r).trans e.le

end MeetBound

theorem interval_iic (x : Set.Iic B) : IntervalBound κ x.val B ↔ MeetBound κ x := by
  refine ⟨?_,fun k => ⟨⟨_,le_rfl,x.property⟩,rfl,(MeetBound.iic_iff _).mpr k⟩⟩
  rintro ⟨y,h,d⟩
  have e : (⟨_,y.property.2⟩ : Set.Iic B) = x := Subtype.ext h
  exact e ▸ (MeetBound.iic_iff y).mp d

theorem interval_at (x : Set.Icc A B) : IntervalBound κ x.val B ↔ MeetBound κ x :=
  (interval_iic (κ := κ) ⟨_,x.property.2⟩).trans (MeetBound.iic_iff _).symm

end Order
