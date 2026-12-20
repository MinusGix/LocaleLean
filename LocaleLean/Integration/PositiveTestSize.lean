/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.IntervalTestSize
import LocaleLean.Integration.NullTestSize

/-! # Reading the size of an open description directly from the exact tests -/

open Cardinal
universe u
namespace Order
variable {L : Type u} [Coframe L] {A B C : L} {κ : Cardinal.{u}} {ι : Type u}

theorem top_bound : IntervalBound κ A ⊤ ↔ MeetBound κ A := by
  refine ⟨?_,fun h => h.interval le_top⟩
  rintro ⟨z,e,h⟩ S n k
  let f (x : L) : Set.Icc A ⊤ := ⟨A ⊔ x,le_sup_left,le_top⟩
  have p (y : Set.Icc A ⊤) (l : y ∈ lowerBounds (f '' S)) : y ≤ z := by
    have t : y.val ≤ A ⊔ sInf S := by
      rw [sup_sInf_eq]
      exact le_iInf fun i => le_iInf fun m => l (Set.mem_image_of_mem _ m)
    exact t.trans ((sup_le le_rfl (k _ (isGLB_sInf S).1)).trans e.ge)
  obtain ⟨T,m,d,c,r⟩ := h _ (n.image _) p
  choose w l t using fun j : T => m j.property
  have : Nonempty ↥T := d.to_subtype
  refine ⟨Set.range w,?_,Set.range_nonempty _,mk_range_le.trans c,fun x a =>
    le_sup_right.trans ((show (f x).val ≤ z.val from r _ ?_).trans e.le)⟩
  · rintro _ ⟨i,rfl⟩
    exact l i
  intro u v
  exact (show f x ≤ f (w ⟨u,v⟩) from sup_le_sup le_rfl
    (a (Set.mem_range_self (⟨u,v⟩ : T)))).trans_eq (t _)

theorem IntervalBound.complemented_iff (a : ℵ₀ ≤ κ) (b : ComplementedBasis L)
    (j : Frame.IsLindelof Lᵒᵈ) :
    IntervalBound κ A B ↔
      ∃ I : Set (LocaleLean.Integration.Clopen L), #I ≤ κ ∧ A = B ⊓ ⨅ i : I, i.val.elt := by
  refine ⟨fun h => h.by_tests _ ?_ ⟨⊤,le_top⟩,?_⟩
  · intro x t
    exact b _ _ (by rintro z ⟨d,k⟩ l; exact t ⟨_,_,k⟩ l)
  rintro ⟨I,k,e⟩
  exact IntervalBound.of_tests a (f := LocaleLean.Integration.Clopen.elt)
    (fun i => HasCountableMeetWitness.of_dual
      (Frame.IsLindelofElem.of_isCompl_of_isLindelof i.isCompl'.dual j)) k e

end Order

open Order SigmaSublocale
namespace SigmaSublocale
variable {X : Type u} [SigmaFrame X] {A B : SigmaSublocale X}
  {κ : Cardinal.{u}}

def OpenTests (κ : Cardinal.{u}) (A : SigmaSublocale X) : Prop :=
  ∃ I : Set X, #I ≤ κ ∧ A = ⨅ i : I, openSub i.val

theorem interval_open_iff (a : ℵ₀ ≤ κ) (fit : IsFitted X) :
    IntervalBound κ A B ↔
      ∃ I : Set X, #I ≤ κ ∧ A = B ⊓ ⨅ i : I, openSub i.val := by
  refine ⟨fun h => h.by_tests openSub (fun x => fit A x)
    ⟨⊤,le_top.trans_eq openSub_top.symm⟩,?_⟩
  rintro ⟨I,k,e⟩
  exact IntervalBound.of_tests a (f := openSub) (fun i =>
    HasCountableMeetWitness.of_dual (Frame.IsLindelofElem.of_isCompl_of_isLindelof
      (openSub_isCompl_closedSub i).dual isLindelof_sigmaSublocale_dual)) k e

theorem open_iff (a : ℵ₀ ≤ κ) (fit : IsFitted X) : OpenTests κ A ↔ MeetBound κ A := by
  rw [← top_bound,interval_open_iff a fit]
  simp only [OpenTests,top_inf_eq]

theorem exact_size_iff {μ : SigmaValuation X} (z : μ.outerSub A = 0)
    (a : ℵ₀ ≤ κ) (fit : IsFitted X) : SigmaGenBound κ ↥(μ.exactAbove A) ↔ OpenTests κ A :=
  (μ.exact_above_size fit z a).trans (open_iff a fit).symm

end SigmaSublocale
