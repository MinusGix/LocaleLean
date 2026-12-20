/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.SigmaIdealFrame
import LocaleLean.Congruence.CountableCover

/-! # Recognizing the original σ-frame in the order of its σ-ideals

The Lindelöf elements of the free frame are exactly the principal ideals.
We also give the recognition test in the language of partial orders, for
use on experimental data without a chosen complete lattice structure.
-/

open SigmaCompleteLattice
noncomputable section

namespace Order
variable {P Q : Type*} [PartialOrder P] [PartialOrder Q]

/-- An upper-bound test for having countable subcovers. -/
def CountableWitness (x : P) : Prop :=
  ∀ S : Set P, (∀ y, (∀ z ∈ S, z ≤ y) → x ≤ y) →
    ∃ T ⊆ S, T.Countable ∧ ∀ y, (∀ z ∈ T, z ≤ y) → x ≤ y

theorem CountableWitness.map {x : P} (h : CountableWitness x) (e : P ≃o Q) :
    CountableWitness (e x) := by
  intro S hS
  obtain ⟨T,s,c,k⟩ := h (e.symm '' S) fun y l => e.le_iff_le.mp (hS (e y) fun z m =>
    e.symm_apply_le.mp (l _ (Set.mem_image_of_mem _ m)))
  refine ⟨e '' T,?_,c.image _,fun y l => e.le_symm_apply.mp (k _ fun z m =>
    e.le_symm_apply.mpr (l _ (Set.mem_image_of_mem _ m)))⟩
  rintro _ ⟨x,m,rfl⟩
  obtain ⟨y,p,rfl⟩ := s m
  simpa

theorem countableWitness_iff {L : Type*} [CompleteLattice L] {x : L} :
    CountableWitness x ↔ HasCountableSubcover x := by
  have test (S : Set L) : (∀ y, (∀ z ∈ S, z ≤ y) → x ≤ y) ↔ x ≤ sSup S :=
    ⟨fun h => h _ fun _ => le_sSup, fun h _ k => h.trans (sSup_le k)⟩
  simp only [CountableWitness,HasCountableSubcover,test]

end Order

namespace SigmaIdeal
variable {X : Type*} [SigmaFrame X] {I : SigmaIdeal X}

/-- Local form of the Lindelöf property of the σ-ideal frame. -/
theorem principal_subcover (x : X) : Order.HasCountableSubcover (principal x) := by
  intro S hS
  rw [principal_le_iff,mem_sSup] at hS
  obtain ⟨U,s,c,k⟩ := InGen.exists_countable hS
  have : Countable ↥U := c.to_subtype
  choose f m t using fun u : U => Set.mem_iUnion₂.mp (s u.property)
  refine ⟨Set.range f,Set.range_subset_iff.mpr m,Set.countable_range _,?_⟩
  rw [principal_le_iff,mem_sSup]
  exact k.mono fun u h => Set.mem_iUnion₂.mpr ⟨f ⟨u,h⟩,Set.mem_range_self _,t ⟨u,h⟩⟩

theorem subcover_iff : Order.HasCountableSubcover I ↔ ∃ x, principal x = I := by
  refine ⟨fun k => ?_,by rintro ⟨x,rfl⟩; exact principal_subcover x⟩
  obtain ⟨T,s,c,t⟩ := k _ (eq_sSup_principal_image I).le
  rcases T.eq_empty_or_nonempty with rfl|ne
  · rw [sSup_empty] at t
    exact ⟨⊥,principal_bot.trans (bot_unique t).symm⟩
  obtain ⟨f,rfl⟩ := c.exists_eq_range ne
  choose x m e using fun n => s (Set.mem_range_self (f := f) n)
  refine ⟨σSup x,le_antisymm (principal_le_iff.mpr (I.σSup_mem x m)) (t.trans (sSup_le ?_))⟩
  rintro _ ⟨i,rfl⟩
  rw [← e i]
  exact principal_mono (le_σSup x i)

theorem principal_witness (x : X) : Order.CountableWitness (principal x) :=
  Order.countableWitness_iff.mpr (principal_subcover x)

/-- The observable order can be read from any copy of its σ-ideals. -/
def recover {P : Type*} [PartialOrder P] (e : SigmaIdeal X ≃o P) :
    X ≃o {x : P // Order.CountableWitness x} :=
  OrderIso.ofSurjective
    (OrderEmbedding.ofMapLEIff (fun x : X =>
      (⟨e (principal x),(principal_witness x).map e⟩ : {x : P // Order.CountableWitness x}))
      fun x y => e.le_iff_le.trans (principal_le_iff.trans mem_principal))
    (by
      rintro ⟨p,k⟩
      obtain ⟨x,h⟩ := subcover_iff.mp (Order.countableWitness_iff.mp (k.map e.symm))
      exact ⟨x,Subtype.ext ((congrArg e h).trans (e.apply_symm_apply p))⟩)

end SigmaIdeal
end
