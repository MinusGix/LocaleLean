/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.BasisGeneration
import LocaleLean.Integration.NullSupersets

/-! # Number of tests needed to specify an exception

The same cardinal bound is visible on the bare order of its exact
null supersets and as the size of a meet witness in either larger order.
-/

open Cardinal
universe u
namespace Order
variable {P Q : Type u} [PartialOrder P] [PartialOrder Q]
  {x : P} {κ : Cardinal.{u}}
namespace MeetBasis
variable {U : Set P} {S : Set U} {z : U}

theorem lower_iff (h : MeetBasis S) (a : ℵ₀ ≤ κ) (l : IsLowerSet U)
    (w : ∀ y ∈ S, HasCountableMeetWitness y.val) :
    MeetBound κ z ↔ MeetBound κ z.val := by
  refine ⟨fun k => ?_,MeetBound.lower l⟩
  obtain ⟨q,t,p⟩ := h.above z
  have : Nonempty (Above S z) := ⟨⟨⟨_,t⟩,p⟩⟩
  have g := h.above_glb (x := z)
  obtain ⟨T,b,n,c,m⟩ := k _ (Set.range_nonempty _) (fun _ r => g.2 r)
  have d : IsGLB (Subtype.val '' T) z.val := by
    refine ⟨?_,fun y r => ?_⟩
    · rintro _ ⟨u,j,rfl⟩
      exact g.1 (b j)
    obtain ⟨u,j⟩ := n
    have i := l (r (Set.mem_image_of_mem _ j)) u.property
    exact m ⟨y,i⟩ fun _ v => r (Set.mem_image_of_mem _ v)
  refine MeetBound.of_glb a d (mk_image_le.trans c) ?_
  rintro _ ⟨u,j,rfl⟩
  obtain ⟨v,rfl⟩ := b j
  exact w _ v.val.property

end MeetBasis
end Order

open Order
namespace SigmaValuation
variable {X : Type u} [SigmaFrame X] (μ : SigmaValuation X)
  {A : SigmaSublocale X} (fit : SigmaSublocale.IsFitted X) (z : μ.outerSub A = 0)
  {κ : Cardinal.{u}} (a : ℵ₀ ≤ κ)

include a fit z

theorem test_size :
    SigmaGenBound κ ↥(μ.exactAbove A) ↔ MeetBound κ (⟨A,z⟩ : μ.nullPieces) :=
  ((μ.exactBasis fit).bound_iff (x := ⟨A,z⟩) a).symm

theorem meet_size :
    MeetBound κ (⟨A,z⟩ : μ.nullPieces) ↔ MeetBound κ A :=
  (μ.exactBasis fit).lower_iff a μ.nullPieces_lower
    (fun _ m => HasCountableMeetWitness.of_dual (SigmaSublocale.IsGDelta.dual_lindelof m))

theorem exact_above_size : SigmaGenBound κ ↥(μ.exactAbove A) ↔ MeetBound κ A :=
  (μ.test_size fit z a).trans (μ.meet_size fit z a)

end SigmaValuation
