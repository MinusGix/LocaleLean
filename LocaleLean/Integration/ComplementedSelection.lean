/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.NullCriterion

/-! # Countable selection on the complemented regions

In a coframe separated from above by complemented elements, the
countable chain condition on the complemented elements is equivalent
to countable selection with the same join for families of these
elements. It suffices even to test covers of top.
-/

open SigmaCompleteLattice
namespace Order
variable {L : Type*} [Coframe L] {A B C : L}

def ComplementedCCC (L : Type*) [Coframe L] : Prop :=
  ∀ S : Set L, (∀ a ∈ S, IsComplemented a) → S.Pairwise Disjoint → S.Countable

def ComplementedBasis (L : Type*) [Coframe L] : Prop :=
  ∀ a b : L, (∀ v, IsComplemented v → b ≤ v → a ≤ v) → a ≤ b

theorem basis_regions (X : Type*) [SigmaFrame X] : ComplementedBasis (SigmaSublocale X) :=
  BoundedJoinIdeal.complemented_separate

/-- A maximal pairwise disjoint family admitted by a predicate. -/
theorem maximal_splitting (P : L → Prop) :
    ∃ T : Set L, (∀ a ∈ T, P a) ∧ T.Pairwise Disjoint ∧
      ∀ b, P b → (∀ a ∈ T, Disjoint b a) → b = ⊥ := by
  let F := {T : Set L | (∀ a ∈ T, P a) ∧ T.Pairwise Disjoint}
  obtain ⟨T,⟨m,p⟩,k⟩ : ∃ T, Maximal (· ∈ F) T := by
    apply zorn_subset
    intro c s h
    refine ⟨⋃₀ c,⟨?_,?_⟩,fun _ => Set.subset_sUnion_of_mem⟩
    · rintro _ ⟨u,t,w⟩
      exact (s t).1 _ w
    rintro _ ⟨u,t,w⟩ _ ⟨v,l,r⟩ n
    obtain ⟨d,g,i,j⟩ := h.directedOn _ t _ l
    exact (s g).2 (i w) (j r) n
  refine ⟨T,m,p,fun b a z => ?_⟩
  have l : insert b T ∈ F := by
    exact ⟨fun x h => h.elim (fun e => e.symm ▸ a) (m _),
      Set.pairwise_insert.mpr ⟨p,fun x g _ => ⟨z x g,(z x g).symm⟩⟩⟩
  exact disjoint_self.mp (z b (k l (Set.subset_insert _ _) (Set.mem_insert _ _)))

variable (basis : ComplementedBasis L)
include basis

theorem ComplementedBasis.split (c : IsComplemented A) (n : ¬ A ≤ B) :
    ∃ D ≤ A, IsComplemented D ∧ D ≠ ⊥ ∧ Disjoint D B := by
  by_contra k
  apply n (basis _ _ ?_)
  rintro V ⟨U,e⟩ l
  obtain ⟨W,d⟩ := c
  exact e.le_left_iff.mpr (disjoint_iff.mpr (Classical.byContradiction fun z =>
    k ⟨A ⊓ U,inf_le_left,⟨_,d.inf_sup e.symm⟩,z,e.symm.disjoint.mono inf_le_right l⟩))

theorem ComplementedBasis.rare_iff :
    IsRare A ↔ ∀ C ≤ A, IsComplemented C → C = ⊥ := by
  constructor
  · rintro h C l ⟨D,k⟩
    have e := top_unique (h D (k.sup_eq_top.ge.trans (sup_le_sup_right l _)))
    exact k.left_unique (e.symm ▸ isCompl_bot_top)
  intro k B h
  apply basis
  rintro V ⟨D,d⟩ l
  have e := d.symm.left_le_iff.mpr
    (codisjoint_iff.mpr (top_unique (h.trans (sup_le_sup_left l _))))
  have z := k D e ⟨V,d.symm⟩
  rw [z] at d
  exact (d.left_unique isCompl_top_bot).ge

theorem ComplementedCCC.select (h : ComplementedCCC L)
    (S : Set L) (m : ∀ a ∈ S, IsComplemented a) :
    ∃ T ⊆ S, T.Countable ∧ sSup T = sSup S := by
  obtain ⟨K,w,p,z⟩ := maximal_splitting (fun a : L => IsComplemented a ∧ ∃ b ∈ S, a ≤ b)
  have c := (h K (fun _ g => (w _ g).1) p).to_subtype
  choose f r l using fun a : K => (w _ a.property).2
  have u : Set.range f ⊆ S := Set.range_subset_iff.mpr r
  refine ⟨_,u,Set.countable_range f,le_antisymm (sSup_le_sSup u) (sSup_le ?_)⟩
  intro A g
  by_contra n
  obtain ⟨D,t,d,b,q⟩ := basis.split (m A g) n
  exact b (z _ ⟨d,A,g,t⟩ fun x a =>
    q.mono_right ((l ⟨x,a⟩).trans (le_sSup (Set.mem_range_self _))))

theorem ComplementedBasis.ccc_iff_top :
    ComplementedCCC L ↔ ∀ S : Set L, (∀ a ∈ S, IsComplemented a) →
      sSup S = ⊤ → ∃ T ⊆ S, T.Countable ∧ sSup T = ⊤ := by
  constructor
  · intro h S m t
    obtain ⟨K,l,c,k⟩ := h.select basis S m
    exact ⟨_,l,c,k.trans t⟩
  intro h S m p
  obtain ⟨K,w,r,z⟩ := maximal_splitting
    (fun a : L => IsComplemented a ∧ ∀ b ∈ S, Disjoint a b)
  have a : ∀ u ∈ S ∪ K, IsComplemented u :=
    fun u k => k.elim (m u) (fun g => (w u g).1)
  have t : sSup (S ∪ K) = ⊤ := by
    by_contra n
    obtain ⟨D,_,d,b,q⟩ := basis.split (show IsComplemented (⊤ : L) from
      ⟨_,isCompl_top_bot⟩) (mt top_unique n)
    exact b (z _ ⟨d,fun _ g => q.mono_right (le_sSup (Or.inl g))⟩
      fun _ g => q.mono_right (le_sSup (Or.inr g)))
  obtain ⟨T,l,c,e⟩ := h _ a t
  apply (c.insert ⊥).mono
  intro u b
  by_cases k : u ∈ T
  · exact .inr k
  obtain ⟨v,i⟩ := m u b
  have j : sSup T ≤ v := by
    apply sSup_le
    intro x g
    apply i.le_right_iff.mpr
    exact (l g).elim (fun y => p y b (fun eq => k (eq ▸ g))) (fun y => (w _ y).2 u b)
  exact .inl (i.left_unique ((top_unique (e.ge.trans j)).symm ▸ isCompl_bot_top))

end Order
