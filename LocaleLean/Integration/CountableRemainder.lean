/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.SigmaSublocale.IdealLattice
import Mathlib.Data.Set.Countable

/-! # The order of countable subsets and its behavior under disjoint sums -/

noncomputable section
namespace CountableRemainder
variable {α β : Type*}

abbrev Small (α : Type*) := {S : Set α // S.Countable}

def split : Small (α ⊕ β) ≃o Small α × Small β where
  toFun S := (⟨_,S.property.preimage Sum.inl_injective⟩,
    ⟨_,S.property.preimage Sum.inr_injective⟩)
  invFun p := ⟨Sum.inl '' p.1.val ∪ Sum.inr '' p.2.val,
    (p.1.property.image _).union (p.2.property.image _)⟩
  left_inv S := by
    apply Subtype.ext
    ext x
    cases x <;> simp
  right_inv p := by
    apply Prod.ext <;> apply Subtype.ext <;> ext x <;> simp
  map_rel_iff' := by
    intro S T
    refine ⟨fun h x k => ?_,fun l => ⟨Set.preimage_mono l,Set.preimage_mono l⟩⟩
    cases x
    · exact h.1 k
    exact h.2 k

def rename (e : α ≃ β) : Small α ≃o Small β where
  toFun S := ⟨_,S.property.image e⟩
  invFun S := ⟨_,S.property.image e.symm⟩
  left_inv S := Subtype.ext (by simp)
  right_inv S := Subtype.ext (by simp)
  map_rel_iff' := Set.image_subset_image_iff e.injective

end CountableRemainder
end
