/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.MeetBound

/-! # From the size of a generating family to the number of meet constraints -/

open Cardinal
universe u
namespace Order
variable {P Q : Type u} [PartialOrder P] [PartialOrder Q]
  {x : P} {κ : Cardinal.{u}}
namespace MeetBound

theorem of_glb {D : Set P} (a : ℵ₀ ≤ κ) (g : IsGLB D x)
    (c : #D ≤ κ) (h : ∀ d ∈ D, HasCountableMeetWitness d) :
    MeetBound κ x := by
  intro S n l
  rcases D.eq_empty_or_nonempty with e|r
  · obtain ⟨z,m⟩ := n
    exact ⟨_,Set.singleton_subset_iff.mpr m,Set.singleton_nonempty _,
      (mk_singleton _).le.trans (one_lt_aleph0.le.trans a),fun _ _ => g.2 (by simp [e])⟩
  have pick (d : D) : ∃ f : ℕ → P, Set.range f ⊆ S ∧
      ∀ z, (∀ i, z ≤ f i) → z ≤ d.val := by
    obtain ⟨T,t,p,b,w⟩ := h _ d.property S n (fun y k => (l y k).trans (g.1 d.property))
    obtain ⟨f,rfl⟩ := b.exists_eq_range p
    refine ⟨f,t,fun y k => w y ?_⟩
    rintro _ ⟨i,rfl⟩
    exact k i
  choose f t w using pick
  let u (p : D × ℕ) := f p.1 p.2
  have : Nonempty ↥D := r.to_subtype
  refine ⟨Set.range u,?_,Set.range_nonempty _,mk_range_le.trans ?_,fun z m => g.2 ?_⟩
  · rintro _ ⟨p,rfl⟩
    exact t p.1 (Set.mem_range_self p.2)
  · simpa only [mk_prod,mk_nat,lift_aleph0,lift_uzero] using
      (mul_le_max_of_aleph0_le_right (le_refl ℵ₀)).trans (max_le c a)
  · intro d k
    exact w ⟨d,k⟩ z fun i => m (Set.mem_range_self ((⟨d,k⟩ : D),i))

theorem lower {U : Set P} (l : IsLowerSet U) {y : U} (h : MeetBound κ y.val) :
    MeetBound κ y := by
  intro S n k
  have a (z : P) (m : z ∈ lowerBounds (Subtype.val '' S)) : z ≤ y.val := by
    obtain ⟨s,v⟩ := n
    have p := l (m (Set.mem_image_of_mem _ v)) s.property
    exact k ⟨z,p⟩ (fun _ r => m (Set.mem_image_of_mem _ r))
  obtain ⟨T,t,b,c,d⟩ := h _ (n.image _) a
  have lift (i : T) : ∃ z : U, z ∈ S ∧ z.val = i.val := t i.property
  choose f m e using lift
  have : Nonempty ↥T := b.to_subtype
  refine ⟨Set.range f,?_,Set.range_nonempty _,mk_range_le.trans c,fun z v => d z.val ?_⟩
  · rintro _ ⟨i,rfl⟩
    exact m _
  intro t r
  exact (show z.val ≤ (f ⟨t,r⟩).val from v (Set.mem_range_self _)).trans_eq (e _)

end MeetBound

/-- Generation by nonempty countable meets and upward closure in the bare order. -/
def SigmaGenerates (D : Set P) : Prop :=
  ∀ x : P, ∃ T ⊆ D, T.Nonempty ∧ T.Countable ∧ ∀ y ∈ lowerBounds T, y ≤ x

def SigmaGenBound (κ : Cardinal.{u}) (P : Type u) [PartialOrder P] : Prop :=
  ∃ D : Set P, #D ≤ κ ∧ SigmaGenerates D

end Order
