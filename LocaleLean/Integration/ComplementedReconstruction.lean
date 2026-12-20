/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.PartitionRefinement
import LocaleLean.Integration.PartitionRecognition

/-! # Reconstructing the entire coframe from its complemented part

An admissible family is a lower set containing bottom and closed under
disjoint countable sums for which every subjoin exists. This uses only
the Boolean order. For any countably based σ-frame the order dual of the
admissible families is the entire sublocale lattice.
-/

open LocaleLean.Integration

namespace Order
variable {L : Type*} [Coframe L]
variable {C : Type*} [PartialOrder C] [OrderBot C]
noncomputable section

/-- The order-theoretic condition on a family of complemented constraints. -/
def IsPartitionIdeal (I : Set C) : Prop :=
  IsLowerSet I ∧ ⊥ ∈ I ∧ ∀ f : ℕ → C, ∀ a, PartitionSum f a → (∀ i, f i ∈ I) → a ∈ I

def PartitionIdeal (C : Type*) [PartialOrder C] [OrderBot C] := {I : Set C // IsPartitionIdeal I}

instance : PartialOrder (PartitionIdeal C) := inferInstanceAs (PartialOrder (Subtype _))

/-- Every formal partition is a cover when tested against arbitrary regions. -/
def PartitionSound (L : Type*) [Coframe L] : Prop :=
  ∀ ⦃f : ℕ → Clopen L⦄ ⦃a⦄, PartitionSum f a → RegionsCover f a

theorem CountableHitTests.sound (tests : CountableHitTests L) : PartitionSound L :=
  fun _ _ h => h.cover tests

/-- All complemented elements disjoint from the region. -/
def avoided (A : L) : Set (Clopen L) := {c | A ≤ c.compl}

theorem avoided_lower (A : L) : IsLowerSet (avoided A) :=
  fun c d e t => le_trans t (show cᶜ ≤ dᶜ from compl_le_compl_iff_le.mpr e)

theorem avoided_antitone : Antitone (avoided (L := L)) := fun _ _ h _ v => h.trans v

theorem avoidAll_avoided (basis : ComplementedBasis L) (A : L) :
    avoidAll (avoided A) = A := by
  refine le_antisymm (basis _ _ ?_) (le_avoidAll.mpr (fun _ h => h))
  rintro c ⟨d,e⟩ h
  exact le_avoidAll.mp le_rfl ⟨d,c,e.symm⟩ h

/-- The trace always has this precise image when the actual covers are supplied. -/
theorem avoided_avoidAll (small : CountableMeetsAt (⊥ : L)) {I : Set (Clopen L)}
    (lower : IsLowerSet I) (empty : ⊥ ∈ I)
    (h : ∀ f : ℕ → Clopen L, ∀ a, Pairwise (fun i j => Disjoint (f i) (f j)) →
      RegionsCover f a → (∀ i, f i ∈ I) → a ∈ I) :
    avoided (avoidAll I) = I := by
  refine Set.Subset.antisymm (fun a e => ?_) (fun c g => le_avoidAll.mp le_rfl c g)
  obtain ⟨f,m,p,t⟩ := avoidAll_refine small lower empty e
  exact h f a p t m

/-- A necessary and sufficient condition for the proposed traces to be admissible. -/
theorem partitionSound_iff :
    PartitionSound L ↔ ∀ A : L, IsPartitionIdeal (avoided A) := by
  refine ⟨fun A Y => ⟨avoided_lower Y,le_top,fun _ _ h => (A h Y).mpr⟩,?_⟩
  intro g f a h Y
  exact ⟨fun e i => e.trans (show aᶜ ≤ (f i)ᶜ from
    compl_le_compl_iff_le.mpr (h.lub.1 (Set.mem_range_self _))),
    (g Y).2.2 f a h⟩

namespace PartitionIdeal

theorem realize (small : CountableMeetsAt (⊥ : L)) (I : PartitionIdeal (Clopen L)) :
    avoided (avoidAll I.val) = I.val :=
  avoided_avoidAll small I.property.1 I.property.2.1
    (fun f a p h => I.property.2.2 f a (h.partition p))

/-- Recover the coframe using only the Boolean order on its complemented elements. -/
def recover (basis : ComplementedBasis L) (small : CountableMeetsAt (⊥ : L))
    (h : PartitionSound L) : L ≃o (PartitionIdeal (Clopen L))ᵒᵈ where
  toFun A := OrderDual.toDual ⟨avoided A,partitionSound_iff.mp h A⟩
  invFun I := avoidAll (OrderDual.ofDual I).val
  left_inv := avoidAll_avoided basis
  right_inv I := congrArg OrderDual.toDual (Subtype.ext (realize small (OrderDual.ofDual I)))
  map_rel_iff' := by
    intro A B
    change avoided B ⊆ avoided A ↔ A ≤ B
    refine ⟨fun e => ?_,fun w => avoided_antitone w⟩
    exact ((le_avoidAll (I := avoided B) (Y := A)).mpr fun _ g => e g).trans
      (avoidAll_avoided basis B).le

/-- Reconstruction for countably based logics, including nonfitted ones. -/
def regions {X : Type*} [SigmaFrame X] (basis : SigmaFrame.HasCountableBasis X) :
    SigmaSublocale X ≃o (PartitionIdeal (Clopen (SigmaSublocale X)))ᵒᵈ :=
  recover (basis_regions X) SigmaSublocale.countableMeets_bot (hitTests_regions basis).sound

end PartitionIdeal
end
end Order
