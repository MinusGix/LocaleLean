/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.ComplementedReconstruction

/-! # A completion of a complete lattice using only order

Keep its complemented elements and recover by partition ideals.
No distributivity instance is needed for the input. There is a
canonical evaluation back in the given lattice.
-/

open LocaleLean.Integration
noncomputable section
namespace Order

section
variable {C E : Type*} [PartialOrder C] [OrderBot C] [PartialOrder E] [OrderBot E]

theorem PartitionSum.mapIso (e : C ≃o E) {f : ℕ → C} {a : C} (h : PartitionSum f a) :
    PartitionSum (e ∘ f) (e a) := by
  refine ⟨?_,?_,fun S => ?_⟩
  · intro i j n z l r
    rw [← e.map_bot,← e.symm_apply_le]
    exact h.pair n (e.symm_apply_le.mpr l) (e.symm_apply_le.mpr r)
  · rw [Set.range_comp]
    exact e.isLUB_image'.mpr h.lub
  obtain ⟨v,s⟩ := h.sub S
  rw [Set.image_comp]
  exact ⟨e v,e.isLUB_image'.mpr s⟩

namespace PartitionIdeal

def pull (e : C ≃o E) (I : PartitionIdeal E) : PartitionIdeal C :=
  ⟨e ⁻¹' I.val,fun _ _ l a => I.property.1 (e.monotone l) a,
    show e ⊥ ∈ I.val from e.map_bot.symm ▸ I.property.2.1,
    fun f a h z => I.property.2.2 (e ∘ f) (e a) (h.mapIso e) z⟩

def congr (e : C ≃o E) : PartitionIdeal C ≃o PartitionIdeal E where
  toFun := pull e.symm
  invFun := pull e
  left_inv I := Subtype.ext (Set.ext fun x => by
    change e.symm (e x) ∈ I.val ↔ x ∈ I.val
    rw [e.symm_apply_apply])
  right_inv I := Subtype.ext (Set.ext fun y => by
    change e (e.symm y) ∈ I.val ↔ y ∈ I.val
    rw [e.apply_symm_apply])
  map_rel_iff' := e.symm.surjective.preimage_subset_preimage_iff

end PartitionIdeal
end

/-- Complements viewed as a suborder. -/
def ComplementedOrder (K : Type*) [CompleteLattice K] := {x : K // IsComplemented x}

namespace ComplementedOrder
variable {K : Type*} [CompleteLattice K]

instance : PartialOrder (ComplementedOrder K) := inferInstanceAs (PartialOrder (Subtype _))

instance : OrderBot (ComplementedOrder K) where
  bot := ⟨_,⟨_,isCompl_bot_top⟩⟩
  bot_le _ := (bot_le : (⊥ : K) ≤ _)

def clopen (L : Type*) [Coframe L] : Clopen L ≃o ComplementedOrder L where
  toFun a := ⟨a.elt,_,a.isCompl'⟩
  invFun x := ⟨x.val,_,x.property.choose_spec⟩
  left_inv _ := Clopen.ext rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

end ComplementedOrder

/-- An order construction applicable to any complete lattice. -/
abbrev PartitionCompletion (K : Type*) [CompleteLattice K] :=
  (PartitionIdeal (ComplementedOrder K))ᵒᵈ

/-- Intersection of all complementary constraints in the ideal. -/
def PartitionCompletion.evaluate {K : Type*} [CompleteLattice K] (I : PartitionCompletion K) : K :=
  sInf {y | ∃ x ∈ (OrderDual.ofDual I).val, IsCompl x.val y}

end Order
end
