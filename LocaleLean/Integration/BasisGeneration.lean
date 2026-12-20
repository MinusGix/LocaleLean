/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.MeetGenerators

/-! # The number of generators of an entire order of tests above one element -/

open Cardinal
universe u
namespace Order
variable {P Q : Type u} [PartialOrder P] [PartialOrder Q]
  {x : P} {κ : Cardinal.{u}}
namespace MeetBasis
variable {S : Set P} (h : MeetBasis S)

/-- The test order seen from x, without any names from P. -/
abbrev Above (S : Set P) (x : P) := {q : S // x ≤ q.val}

def forget (q : Above S x) := q.val.val

theorem injective : Function.Injective (forget (S := S) (x := x)) :=
  fun _ _ t => Subtype.ext (Subtype.ext t)

include h

theorem above_glb : IsGLB (Set.range (forget (S := S) (x := x))) x := by
  refine ⟨?_,fun z l => h.determine x z (fun y m p => ?_)⟩
  · rintro _ ⟨q,rfl⟩
    exact q.property
  · exact l (Set.mem_range_self (f := forget) (⟨⟨_,m⟩,p⟩ : Above S x))

theorem generation {D : Set (Above S x)} (n : D.Nonempty) :
    SigmaGenerates D ↔ IsGLB (forget '' D) x := by
  constructor
  · intro k
    refine ⟨?_,fun z l => h.determine x z (fun q t a => ?_)⟩
    · rintro _ ⟨d,-,rfl⟩
      exact d.property
    obtain ⟨T,u,p,c,w⟩ := k ⟨⟨q,t⟩,a⟩
    obtain ⟨y,g⟩ := h.complete _ (p.image forget)
    have b := h.closed _ (show forget '' T ⊆ S by
      rintro _ ⟨d,-,rfl⟩
      exact d.val.property) (p.image _) (c.image _) _ g
    have r : x ≤ y := g.2 (by
      rintro _ ⟨d,-,rfl⟩
      exact d.property)
    exact (g.2 (fun _ m => l (Set.image_mono u m))).trans
      (show y ≤ q from w ⟨⟨_,b⟩,r⟩ fun _ m => g.1 (Set.mem_image_of_mem _ m))
  intro g q
  obtain ⟨T,l,p,c,w⟩ := h.witness _ q.val.property _ (n.image forget)
    (fun _ r => (g.2 r).trans q.property)
  have lift (i : T) : ∃ d ∈ D, forget d = i.val := l i.property
  choose f m e using lift
  have : Nonempty ↥T := p.to_subtype
  have : Countable ↥T := c
  refine ⟨Set.range f,?_,Set.range_nonempty _,Set.countable_range _,fun y u =>
    w (forget y) ?_⟩
  · rintro _ ⟨i,rfl⟩
    exact m _
  intro z t
  exact (show forget y ≤ forget (f ⟨z,t⟩) from u (Set.mem_range_self _)).trans_eq (e _)

theorem bound_iff (a : ℵ₀ ≤ κ) :
    MeetBound κ x ↔ SigmaGenBound κ (Above S x) := by
  obtain ⟨q,t,l⟩ := h.above x
  have : Nonempty (Above S x) := ⟨⟨⟨_,t⟩,l⟩⟩
  constructor
  · intro b
    have g := h.above_glb (x := x)
    obtain ⟨T,v,n,c,d⟩ := b _ (Set.range_nonempty _) (fun _ r => g.2 r)
    have w (i : T) : ∃ u : Above S x, forget u = i.val := v i.property
    choose f e using w
    have : Nonempty ↥T := n.to_subtype
    refine ⟨_,mk_range_le.trans c,(h.generation (Set.range_nonempty f)).mpr ?_⟩
    refine ⟨?_,fun y p => d y ?_⟩
    · rintro _ ⟨u,-,rfl⟩
      exact u.property
    intro z r
    exact (p (Set.mem_image_of_mem _ (Set.mem_range_self (⟨z,r⟩ : T)))).trans_eq (e _)
  rintro ⟨D,c,k⟩
  obtain ⟨_,j,m,-⟩ := k ⟨⟨_,t⟩,l⟩
  refine MeetBound.of_glb a ((h.generation (m.mono j)).mp k) (mk_image_le.trans c) ?_
  rintro _ ⟨u,-,rfl⟩
  exact h.witness _ u.val.property

end MeetBasis
end Order
