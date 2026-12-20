/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.ComplementedSelection

/-! # The regular part of a region

In a coframe with a complemented meet basis double co-Heyting
negation is exactly the join of the complemented elements below.
With the countable chain condition all these joins reduce to
sequences. Rare elements are then detectable by countable covers.
-/

open SigmaCompleteLattice
namespace Order
variable {L : Type*} [Coframe L] {A B C : L}

theorem rare_iff_hnot : IsRare A ↔ ￢A = ⊤ :=
  ⟨fun h => top_unique (h _ (sup_hnot_self _).ge),fun h _ l =>
    h ▸ hnot_le_iff_codisjoint_right.mpr (codisjoint_iff.mpr (top_unique l))⟩

theorem rare_iff_double : IsRare A ↔ ￢￢A = ⊥ := by
  rw [rare_iff_hnot]
  exact ⟨fun e => by rw [e,hnot_top],
    fun e => by rw [← hnot_hnot_hnot A,e,hnot_bot]⟩

theorem rare_boundary (A : L) : IsRare (A ⊓ ￢A) :=
  rare_iff_hnot.mpr (by rw [hnot_inf,sup_hnot_self])

theorem double_le_iff (k : IsComplemented C) : C ≤ ￢￢A ↔ C ≤ A := by
  obtain ⟨D,h⟩ := k
  exact ⟨fun l => l.trans hnot_hnot_le,fun l =>
    (show C = ￢￢C by rw [h.hnot_eq,h.symm.hnot_eq]).le.trans
      (hnot_le_hnot (hnot_le_hnot l))⟩

variable (basis : ComplementedBasis L)
include basis

theorem ComplementedBasis.hnot (A : L) :
    ￢A = sSup {C | IsComplemented C ∧ Disjoint C A} := by
  refine le_antisymm (hnot_le_iff_codisjoint_right.mpr (codisjoint_iff.mpr (top_unique ?_)))
    (sSup_le fun C h => h.2.le_of_codisjoint codisjoint_hnot_right)
  apply basis
  rintro V ⟨D,d⟩ l
  have k := le_sSup (show D ∈ {C | IsComplemented C ∧ Disjoint C A} from
    ⟨⟨_,d.symm⟩,d.symm.disjoint.mono_right (le_sup_left.trans l)⟩)
  exact d.sup_eq_top.ge.trans (sup_le le_rfl (k.trans (le_sup_right.trans l)))

theorem ComplementedBasis.double (A : L) :
    ￢￢A = sSup {C | IsComplemented C ∧ C ≤ A} := by
  refine le_antisymm ?_ (sSup_le fun C k => (double_le_iff k.1).mpr k.2)
  rw [basis.hnot (￢A)]
  exact sSup_le_sSup fun C m =>
    ⟨m.1,m.2.le_of_codisjoint codisjoint_hnot_left⟩

theorem ComplementedBasis.regular_le :
    ￢￢A ≤ ￢￢B ↔ ∀ C ≤ A, IsComplemented C → C ≤ B := by
  refine ⟨fun l C h k => ((double_le_iff k).mpr h).trans (l.trans hnot_hnot_le),fun k => ?_⟩
  rw [basis.double A]
  exact sSup_le fun C m => (double_le_iff m.1).mpr (k _ m.2 m.1)

variable (cc : ComplementedCCC L)
include cc

theorem ComplementedCCC.sequence (S : Set L) (m : ∀ a ∈ S, IsComplemented a) (b : ⊥ ∈ S) :
    ∃ f : ℕ → L, (∀ i, f i ∈ S) ∧ σSup f = sSup S := by
  obtain ⟨T,l,c,e⟩ := cc.select basis S m
  obtain ⟨f,u⟩ := (c.insert ⊥).exists_eq_range (Set.insert_nonempty _ _)
  refine ⟨f,fun i => Set.insert_subset b l (u.symm ▸ Set.mem_range_self i),?_⟩
  change iSup f = sSup S
  rw [← sSup_range,← u,sSup_insert,bot_sup_eq,e]

theorem ComplementedCCC.supplement (A : L) :
    ∃ c d : ℕ → L, (∀ i, IsCompl (c i) (d i)) ∧ A ≤ ⨅ i, c i ∧ σSup d = ￢A := by
  obtain ⟨d,m,k⟩ := cc.sequence basis {C | IsComplemented C ∧ Disjoint C A}
    (fun _ h => h.1) ⟨⟨_,isCompl_bot_top⟩,disjoint_bot_left⟩
  choose c e using fun i => (m i).1
  exact ⟨c,d,fun i => (e i).symm,le_iInf fun i =>
    (e i).le_right_iff.mpr (m i).2.symm,k.trans (basis.hnot A).symm⟩

theorem ComplementedCCC.regular (A : L) :
    ∃ c : ℕ → L, (∀ i, IsComplemented (c i)) ∧ (∀ i, c i ≤ A) ∧ σSup c = ￢￢A := by
  obtain ⟨c,m,k⟩ := cc.sequence basis {C | IsComplemented C ∧ C ≤ A}
    (fun _ h => h.1) ⟨⟨_,isCompl_bot_top⟩,bot_le⟩
  exact ⟨c,fun i => (m i).1,fun i => (m i).2,k.trans (basis.double A).symm⟩

theorem ComplementedCCC.rare_iff :
    IsRare A ↔ ∃ d : ℕ → L, (∀ i, IsComplemented (d i)) ∧ (∀ i, Disjoint (d i) A) ∧
      σSup d = ⊤ := by
  constructor
  · intro h
    obtain ⟨_,d,k,l,t⟩ := cc.supplement basis A
    exact ⟨d,fun i => ⟨_,(k i).symm⟩,fun i => (k i).symm.disjoint.mono_right
      (l.trans (iInf_le _ i)),t.trans (rare_iff_hnot.mp h)⟩
  rintro ⟨d,_,r,e⟩
  exact rare_iff_hnot.mpr (top_unique (e.ge.trans
    (σSup_le _ _ fun i => (r i).le_of_codisjoint codisjoint_hnot_right)))

end Order
