/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.InternalNullTest

/-! # Rare envelopes are equivalent to the countable chain condition

On any σ-frame, every rare region has a rare upper bound given by
countably many complemented tests if and only if the complemented
regions have no uncountable disjoint family. The upper bound is
allowed to differ from the original region.
-/

open SigmaCompleteLattice
namespace Order

/-- Meet witnesses here refer to the full lattice, including
elements that are not rare. -/
def RareEnvelopes (M : Type*) [CompleteLattice M] : Prop :=
  ∀ A : M, IsRare A → ∃ B, A ≤ B ∧ IsRare B ∧ HasCountableMeetWitness B

theorem RareEnvelopes.map {M N : Type*} [CompleteLattice M] [CompleteLattice N]
    (e : M ≃o N) (s : RareEnvelopes M) : RareEnvelopes N := by
  intro A r
  obtain ⟨B,l,t,w⟩ := s _ ((IsRare.map_iff e.symm A).mpr r)
  exact ⟨_,e.symm_apply_le.mp l,(IsRare.map_iff e B).mpr t,w.map e⟩

variable {L : Type*} [Coframe L]

theorem RareEnvelopes.ccc (e : RareEnvelopes L) : ComplementedCCC L := by
  intro S m p
  let F := (fun x : L => ￢x) '' S
  let A := sInf F
  have c (x) (h : x ∈ S) : IsCompl x (￢x) := by
    obtain ⟨_,k⟩ := m _ h
    rwa [k.hnot_eq]
  obtain ⟨B,l,b,w⟩ := e _ (rare_boundary A)
  have d : ∀ y ∈ lowerBounds (insert (￢A) F), y ≤ B := by
    intro y k
    exact (le_inf (le_sInf (fun _ i => k (Set.mem_insert_of_mem _ i)))
      (k (Set.mem_insert _ _))).trans l
  obtain ⟨T,s,_,t,g⟩ := w _ (Set.insert_nonempty _ _) d
  refine ((t.image (fun x : L => ￢x)).insert ⊥).mono ?_
  intro x h
  by_cases a : ￢x ∈ T
  · exact Set.mem_insert_of_mem _ ⟨_,a,(c x h).symm.hnot_eq⟩
  have z : x ≤ B := by
    apply g
    intro y i
    rcases Set.mem_insert_iff.mp (s i) with r|r
    · rw [r]
      exact ((c x h).disjoint.mono_right (sInf_le
        (show ￢x ∈ F from Set.mem_image_of_mem _ h))).le_of_codisjoint codisjoint_hnot_right
    obtain ⟨u,j,rfl⟩ := r
    exact (c u j).le_right_iff.mpr (p h j (fun eq => a (eq.symm ▸ i)))
  have k := c x h
  have q := top_unique (b _ (k.sup_eq_top.ge.trans (sup_le_sup z le_rfl)))
  exact Set.mem_insert_iff.mpr (Or.inl (k.left_unique (q.symm ▸ isCompl_bot_top)))

theorem ComplementedCCC.envelopes (c : ComplementedCCC L) (b : ComplementedBasis L)
    (lin : Frame.IsLindelof Lᵒᵈ) : RareEnvelopes L := by
  intro A a
  obtain ⟨U,V,h,m,t⟩ := c.supplement b A
  rw [rare_iff_hnot.mp a] at t
  refine ⟨_,m,b.rare_iff.mpr ?_,?_⟩
  · rintro C l ⟨D,k⟩
    have d : ⊤ ≤ D := t.ge.trans (σSup_le _ _ fun i =>
      k.le_right_iff.mpr ((h i).symm.disjoint.mono_right (l.trans (iInf_le _ i))))
    exact k.left_unique ((top_unique d).symm ▸ isCompl_bot_top)
  have z := Frame.IsLindelofElem.σSup (fun i => OrderDual.toDual (U i)) fun i =>
    Frame.IsLindelofElem.of_isCompl_of_isLindelof (h i).dual lin
  rintro S ⟨x,r⟩ g
  obtain ⟨T,u,k,y⟩ := z (show Set Lᵒᵈ from S) (g _ (isGLB_sInf S).1)
  let M : Set L := T
  refine ⟨insert x M,Set.insert_subset r u,Set.insert_nonempty _ _,
    (show M.Countable from k).insert x,fun _ p => ?_⟩
  exact (le_sInf fun _ j => p (Set.mem_insert_of_mem x j)).trans (show sInf M ≤ ⨅ i, U i from y)

theorem ccc_iff_envelopes (b : ComplementedBasis L) (lin : Frame.IsLindelof Lᵒᵈ) :
    ComplementedCCC L ↔ RareEnvelopes L :=
  ⟨fun c => c.envelopes b lin,RareEnvelopes.ccc⟩

theorem ccc_regions {X : Type*} [SigmaFrame X] :
    ComplementedCCC (SigmaSublocale X) ↔ RareEnvelopes (SigmaSublocale X) :=
  ccc_iff_envelopes (basis_regions X) SigmaSublocale.isLindelof_sigmaSublocale_dual

end Order
