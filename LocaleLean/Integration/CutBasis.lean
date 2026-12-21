/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.DecisionKernel

/-! # A local supply of complemented cuts

The cuts need no top and no operation as input. All decisions below a
cut must be present. This suffices to recognize disjoint countable
partition sums by the same order test as on the full Boolean algebra.
-/

open Order LocaleLean.Integration
noncomputable section
namespace Order
variable {L M : Type*} [Coframe L] [Coframe M] {A B : L} {F : L → M}

/-- A lower set of complemented cuts with countably witnessed
complements forming a meet basis. -/
structure CutBasis (L : Type*) [Coframe L] where
  carrier : Set (Clopen L)
  empty : ⊥ ∈ carrier
  lower : IsLowerSet carrier
  small : ∀ c ∈ carrier, HasCountableMeetWitness c.compl
  test : ∀ x y : L, (∀ c ∈ carrier, y ≤ c.compl → x ≤ c.compl) → x ≤ y

namespace CutBasis
variable (B : CutBasis L)

/-- The input order for reconstruction. -/
def Cuts := ↥B.carrier

instance : PartialOrder B.Cuts := inferInstanceAs (PartialOrder ↥B.carrier)

instance : OrderBot B.Cuts where
  bot := ⟨⊥,B.empty⟩
  bot_le _ := (bot_le : (⊥ : Clopen L) ≤ _)

def val (c : B.Cuts) : Clopen L := c.val

theorem member (c : B.Cuts) : B.val c ∈ B.carrier := c.property

theorem val_le {x y : B.Cuts} : B.val x ≤ B.val y ↔ x ≤ y := Iff.rfl

theorem disjoint {x y : B.Cuts} :
    Disjoint (B.val x) (B.val y) ↔ Disjoint x y := by
  refine ⟨fun k u l r => k (B.val_le.mpr l) (B.val_le.mpr r),?_⟩
  intro h u l r
  exact h (show (⟨u,B.lower l (B.member x)⟩ : B.Cuts) ≤ x from l) r

theorem lub {S : Set B.Cuts} {x : B.Cuts} :
    IsLUB (B.val '' S) (B.val x) ↔ IsLUB S x := by
  refine ⟨IsLUB.of_image (B.val_le),fun h => ⟨?_,?_⟩⟩
  · rintro _ ⟨y,d,rfl⟩
    exact h.1 d
  intro u l
  let y : B.Cuts := ⟨B.val x ⊓ u,B.lower inf_le_left (B.member x)⟩
  have q : x ≤ y := h.2 fun _ d =>
    le_inf (B.val_le.mpr (h.1 d)) (l (Set.mem_image_of_mem _ d))
  exact (B.val_le.mpr q).trans inf_le_right

theorem partition {f : ℕ → B.Cuts} {a : B.Cuts} :
    PartitionSum (B.val ∘ f) (B.val a) ↔ PartitionSum f a := by
  constructor
  · intro k
    refine ⟨fun i j n => B.disjoint.mp (k.pair n),?_,fun S => ?_⟩
    · exact B.lub.mp (by rw [← Set.range_comp]; exact k.lub)
    obtain ⟨v,h⟩ := k.sub S
    have t : v ≤ B.val a :=
      h.2 (fun _ m => k.lub.1 (Set.image_subset_range _ _ m))
    exact ⟨⟨v,B.lower t (B.member a)⟩,B.lub.mp (by rw [← Set.image_comp]; exact h)⟩
  intro k
  refine ⟨fun i j n => B.disjoint.mpr (k.pair n),?_,fun S => ?_⟩
  · rw [Set.range_comp,B.lub]
    exact k.lub
  obtain ⟨v,h⟩ := k.sub S
  rw [Set.image_comp]
  exact ⟨_,B.lub.mpr h⟩

end CutBasis
end Order
end
