/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.SigmaSublocale.SigmaFilters
import Mathlib.SetTheory.Cardinal.Arithmetic

/-! # The number of meet constraints required by a product -/

open Cardinal
universe u
namespace Order
variable {P Q : Type u} [PartialOrder P] [PartialOrder Q]
  {x : P} {κ : Cardinal.{u}}

/-- The cardinal version of countable meet witnesses, phrased on a
poset. No completeness of the input is required. -/
def MeetBound (κ : Cardinal.{u}) (x : P) : Prop :=
  ∀ S : Set P, S.Nonempty → (∀ y ∈ lowerBounds S, y ≤ x) →
    ∃ T ⊆ S, T.Nonempty ∧ #T ≤ κ ∧ ∀ y ∈ lowerBounds T, y ≤ x

namespace MeetBound

theorem countable : MeetBound ℵ₀ x ↔ HasCountableMeetWitness x := by
  simp only [MeetBound,HasCountableMeetWitness,Cardinal.mk_le_aleph0_iff,
    Set.countable_coe_iff]

theorem map (e : P ≃o Q) (b : MeetBound κ x) : MeetBound κ (e x) := by
  intro S ne h
  obtain ⟨T,l,n,k,v⟩ := b (e.symm '' S) (ne.image _) (fun y t =>
    e.le_iff_le.mp (h _ fun _ z => e.le_symm_apply.mp (t (Set.mem_image_of_mem _ z))))
  refine ⟨e '' T,?_,n.image e,(Cardinal.mk_image_le).trans k,fun y t =>
    e.symm_apply_le.mp (v _ fun _ z => e.symm_apply_le.mpr ?_)⟩
  · rintro _ ⟨z,d,rfl⟩
    obtain ⟨w,a,rfl⟩ := l d
    rwa [e.apply_symm_apply]
  exact t (Set.mem_image_of_mem _ z)

theorem map_iff (e : P ≃o Q) : MeetBound κ (e x) ↔ MeetBound κ x :=
  ⟨fun t => by simpa only [e.symm_apply_apply] using t.map e.symm,fun h => h.map e⟩

theorem mono {τ : Cardinal.{u}} (h : MeetBound κ x) (l : κ ≤ τ) : MeetBound τ x := by
  intro S n p
  obtain ⟨T,m,o,c,k⟩ := h S n p
  exact ⟨T,m,o,c.trans l,k⟩

/-- Select indices, retaining cardinal control even when the family repeats. -/
theorem indexed (h : MeetBound κ x) {J : Type u} [Nonempty J] (f : J → P)
    (l : ∀ y, (∀ j, y ≤ f j) → y ≤ x) :
    ∃ T : Set J, T.Nonempty ∧ #T ≤ κ ∧ ∀ y, (∀ j ∈ T, y ≤ f j) → y ≤ x := by
  obtain ⟨S,m,n,c,k⟩ := h _ (Set.range_nonempty f) fun y a =>
    l y (fun j => a (Set.mem_range_self j))
  choose w e using fun s : S => m s.property
  have : Nonempty ↥S := n.to_subtype
  refine ⟨_,Set.range_nonempty w,mk_range_le.trans c,fun y t => k _ ?_⟩
  intro z p
  exact (t _ (Set.mem_range_self (⟨z,p⟩ : S))).trans_eq (e _)

variable {ι : Type u} {X : ι → Type u} [∀ i, PartialOrder (X i)] [∀ i, OrderBot (X i)]
  {z : ∀ i, X i}

/-- An inequality fixing all coordinates fixes each coordinate separately. -/
theorem at_index (h : MeetBound κ z) (i : ι) : MeetBound κ (z i) := by
  classical
  intro S n l
  have : Nonempty ↥S := n.to_subtype
  let f (x : S) : ∀ j, X j := Function.update ⊥ i x.val
  have o (y) (k : ∀ x, y ≤ f x) : y ≤ z := by
    intro j
    by_cases a : j = i
    · subst j
      apply l
      intro p m
      simpa only [f,Function.update_self] using k ⟨p,m⟩ i
    exact (k (Classical.arbitrary _) j).trans (by
      rw [show f _ j = (⊥ : X j) from Function.update_of_ne a _ _]
      exact bot_le)
  obtain ⟨T,b,c,t⟩ := h.indexed f o
  refine ⟨Subtype.val '' T,by rintro _ ⟨p,_,rfl⟩; exact p.property,b.image _,
    mk_image_le.trans c,fun y k => ?_⟩
  let v : ∀ j, X j := Function.update ⊥ i y
  have m (x : S) (r : x ∈ T) : v ≤ f x := by
    intro j
    by_cases a : j = i
    · subst j
      simpa only [v,f,Function.update_self] using
        (show y ≤ x.val from k (Set.mem_image_of_mem _ r))
    rw [show v j = (⊥ : X j) from Function.update_of_ne a _ _]
    exact bot_le
  simpa only [v,Function.update_self] using t v m i

theorem combine (D : Set ι) (m : ∀ i ∈ D, MeetBound κ (z i))
    (v : ∀ i ∉ D, ∀ y, y ≤ z i) (a : ℵ₀ ≤ κ) (h : #D ≤ κ) : MeetBound κ z := by
  classical
  intro S n l
  have : Nonempty ↥S := n.to_subtype
  have p (i : D) : ∃ T : Set ↥S, T.Nonempty ∧ #T ≤ κ ∧
      ∀ y, (∀ t ∈ T, y ≤ t.val i.val) → y ≤ z i.val := by
    apply (m i.val i.property).indexed (fun u : S => u.val i.val)
    intro y k
    let u : ∀ j, X j := Function.update ⊥ i.val y
    have w : u ∈ lowerBounds S := by
      intro x r j
      by_cases e : j = i.val
      · subst j
        rw [show u i.val = y from Function.update_self _ _ _]
        exact k ⟨x,r⟩
      rw [show u j = (⊥ : X j) from Function.update_of_ne e _ _]
      exact bot_le
    simpa only [u,Function.update_self] using l _ w i.val
  choose T _ c k using p
  obtain ⟨x,j⟩ := n
  let U := insert (⟨x,j⟩ : S) (⋃ i, T i)
  have q : #(⋃ i, T i) ≤ κ := (mk_iUnion_le T).trans
    ((mul_le_mul' h (ciSup_le' c)).trans_eq (mul_eq_self a))
  have d : #U ≤ κ := mk_insert_le.trans ((add_le_add q (one_lt_aleph0.le.trans a)).trans_eq
    (add_eq_self a))
  refine ⟨Subtype.val '' U,by rintro _ ⟨u,_,rfl⟩; exact u.property,
    (Set.insert_nonempty _ _).image _,mk_image_le.trans d,fun y t i => ?_⟩
  by_cases e : i ∈ D
  · exact k ⟨i,e⟩ (y i) fun u r => t (Set.mem_image_of_mem _
      (Set.mem_insert_of_mem _ (Set.mem_iUnion.mpr ⟨⟨i,e⟩,r⟩))) i
  exact v i e _

theorem product_bound (m : ∀ i, HasCountableMeetWitness (⊥ : X i))
    (a : ℵ₀ ≤ κ) (h : #ι ≤ κ) : MeetBound κ (⊥ : ∀ i, X i) := by
  apply combine Set.univ (fun i _ => (countable.mpr (m i)).mono a)
    (fun _ n => False.elim (n trivial)) a
  rwa [mk_univ]

variable [∀ i, OrderTop (X i)]

theorem support (b : MeetBound κ z) : #{i | z i ≠ ⊤} ≤ κ := by
  classical
  let D := {i | z i ≠ ⊤}
  rcases isEmpty_or_nonempty ↥D with q|q
  · change #D ≤ κ
    rw [mk_eq_zero]
    exact zero_le
  let f (i : D) (j : ι) : X j := if i.val = j then z j else ⊤
  have h (x : ∀ i, X i) (l : ∀ i, x ≤ f i) : x ≤ z := by
    intro i
    by_cases e : i ∈ D
    · simpa only [f,ite_true] using l ⟨i,e⟩ i
    exact le_top.trans_eq (not_not.mp e).symm
  obtain ⟨T,_,k,v⟩ := b.indexed f h
  have m (i : D) : i ∈ T := by
    by_contra d
    let u (j : ι) : X j := if i.val = j then ⊤ else ⊥
    have t : ∀ j ∈ T, u ≤ f j := by
      intro j l y
      by_cases e : i.val = y
      · subst y
        have a : j.val ≠ i.val := fun w => d (Subtype.ext w ▸ l)
        rw [show f j i.val = ⊤ from ite_eq_right a]
        exact le_top
      rw [show u y = ⊥ from ite_eq_right e]
      exact bot_le
    have a : (⊤ : X i.val) ≤ z i.val := by simpa only [u,ite_true] using v u t i.val
    exact i.property (top_unique a)
  rwa [Set.eq_univ_of_forall m,mk_univ] at k

theorem product_at (a : ℵ₀ ≤ κ) :
    MeetBound κ z ↔ #{i | z i ≠ ⊤} ≤ κ ∧ ∀ i, MeetBound κ (z i) :=
  ⟨fun h => ⟨h.support,h.at_index⟩,fun ⟨h,m⟩ =>
    combine _ (fun i _ => m i) (fun _ n _ => le_top.trans_eq (not_not.mp n).symm) a h⟩

theorem product_lower (n : ∀ i, (⊤ : X i) ≠ ⊥)
    (b : MeetBound κ (⊥ : ∀ i, X i)) : #ι ≤ κ := by
  have h : {i | (⊥ : ∀ j, X j) i ≠ ⊤} = Set.univ :=
    Set.eq_univ_of_forall fun i => (n i).symm
  simpa only [h,mk_univ] using b.support

theorem product_iff (n : ∀ i, (⊤ : X i) ≠ ⊥)
    (m : ∀ i, HasCountableMeetWitness (⊥ : X i)) (a : ℵ₀ ≤ κ) :
    MeetBound κ (⊥ : ∀ i, X i) ↔ #ι ≤ κ :=
  ⟨product_lower n,product_bound m a⟩

end MeetBound
end Order
