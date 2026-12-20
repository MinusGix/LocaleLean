/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Congruence.Selection
import LocaleLean.SigmaSublocale.SigmaFilters

/-! # Recovery from the elements admitting countable subcovers

This is the order dual of the filter representation. Countable joins
of these elements are again of this kind. Their lower closure is the
least lower family closed under countable joins and covering top.
-/

namespace Order
open OrderDual
variable {L : Type*} [CompleteLattice L]

/-- Countable directedness includes the empty family. Order by inclusion. -/
abbrev CountableJoinIdeal (P : Type*) [PartialOrder P] := (SigmaFilter Pᵒᵈ)ᵒᵈ

/-- Lindelöf elements in the indicated order. -/
abbrev CoverElement (L : Type*) [CompleteLattice L] := {k : L // HasCountableSubcover k}

theorem HasCountableSubcover.bot : HasCountableSubcover (⊥ : L) :=
  fun _ _ => ⟨∅,Set.empty_subset _,Set.countable_empty,bot_le⟩

/-- Any countably closed lower family covering top must contain all
these elements, independent of the generation hypothesis. -/
theorem HasCountableSubcover.mem {P : Set L} (lower : IsLowerSet P)
    (closed : ∀ S ⊆ P, S.Countable → SupSet.sSup S ∈ P) (cover : SupSet.sSup P = ⊤)
    {k : L} (h : HasCountableSubcover k) : k ∈ P := by
  obtain ⟨S,s,c,l⟩ := h P (le_top.trans cover.ge)
  exact lower l (closed _ s c)

def coveredByOne (L : Type*) [CompleteLattice L] : Set L :=
  {a | ∃ k : CoverElement L, a ≤ k.val}

theorem coveredByOne_lower : IsLowerSet (coveredByOne L) := by
  rintro _ _ h ⟨k,e⟩
  exact ⟨k,h.trans e⟩

theorem coveredByOne_closed (S : Set L) (t : S ⊆ coveredByOne L) (c : S.Countable) :
    sSup S ∈ coveredByOne L := by
  choose k h using fun x : S => t x.property
  have : Countable S := c.to_subtype
  let T := Set.range (fun x => (k x).val)
  have m : HasCountableSubcover (sSup T) :=
    HasCountableSubcover.sSup (Set.countable_range _) (by rintro _ ⟨x,rfl⟩; exact (k x).property)
  exact ⟨⟨_,m⟩,sSup_le fun a u => (h ⟨a,u⟩).trans (le_sSup (Set.mem_range_self _))⟩

variable (gen : GeneratedByCountableSubcovers L)
include gen

theorem GeneratedByCountableSubcovers.cover_small : sSup (coveredByOne L) = ⊤ :=
  top_unique (gen _ _ fun k h _ => le_sSup (show k ∈ coveredByOne L from ⟨⟨_,h⟩,le_rfl⟩))

theorem GeneratedByCountableSubcovers.dual_basis :
    MeetBasis {x : Lᵒᵈ | HasCountableSubcover (ofDual x)} where
  complete S _ := ⟨_,isGLB_sInf S⟩
  above _ := ⟨toDual ⊥,HasCountableSubcover.bot,bot_le (α := L)⟩
  determine p q h := gen _ _ fun k t l => h (toDual k) t l
  witness x t S n h := by
    obtain ⟨z,m⟩ := n
    obtain ⟨T,s,c,g⟩ := t (show Set L from S) (h _ (isGLB_sInf S).1)
    exact ⟨insert z T,Set.insert_subset m s,Set.insert_nonempty _ _,c.insert z,
      fun _ b => g.trans (sSup_le fun _ a => b (Set.mem_insert_of_mem z a))⟩
  closed S h _ c p g := by
    rw [g.unique (isGLB_sInf S)]
    exact HasCountableSubcover.sSup (T := (show Set L from S)) c (fun _ m => h m)

/-- The input needs only the order of the cover elements. -/
noncomputable def GeneratedByCountableSubcovers.recover :
    L ≃o CountableJoinIdeal (CoverElement L) := gen.dual_basis.orderIso.dual

theorem GeneratedByCountableSubcovers.recover_apply (a : L) (k : CoverElement L) :
    toDual k ∈ (ofDual (gen.recover a)).val ↔ k.val ≤ a := Iff.rfl

end Order

namespace SigmaSublocale
open Order
variable {X : Type*} [SigmaFrame X]

/-- A sequence of least dense parts of closed regions suffices. -/
theorem clear_sequence {K : SigmaSublocale X} (k : HasCountableSubcover K)
    (b : SigmaFrame.HasCountableBasis X) :
    ∃ u : ℕ → X, K = ⨆ i, clearCongr (SigmaIdeal.principal (u i)) := by
  obtain ⟨T,c,m,e⟩ := (hasCountableSubcover_iff b _).mp k
  obtain ⟨v,q⟩ := (c.insert ⊥).exists_eq_range (Set.insert_nonempty _ _)
  have t (i) : ∃ u, v i = clearCongr (SigmaIdeal.principal u) := by
    have h : v i ∈ insert ⊥ T := q.symm ▸ Set.mem_range_self i
    rcases h with h|h
    · exact ⟨⊤,h.trans (bot_unique ((clear_principal_le_iff _ _).mpr fun _ _ => le_top)).symm⟩
    exact m _ h
  choose u d using t
  have z : (⨆ i, v i) = K := by
    rw [← sSup_range,← q,sSup_insert,bot_sup_eq,e]
    rfl
  exact ⟨_,z.symm.trans (iSup_congr d)⟩

end SigmaSublocale
