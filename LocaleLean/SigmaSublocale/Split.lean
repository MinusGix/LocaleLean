/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.SigmaSublocale.QuotientEquiv
import Mathlib.Order.LatticeIntervals

/-! # Splitting the sublocale lattice at a complemented pair -/

namespace Order
variable {L : Type*} [Coframe L] {a b : L}

/-- Decomposition into complementary regions. Only finite distributivity enters. -/
def splitAt (h : IsCompl a b) : L ≃o Set.Iic a × Set.Iic b where
  toFun z := (⟨z ⊓ a, Set.mem_Iic.mpr inf_le_right⟩, ⟨z ⊓ b, Set.mem_Iic.mpr inf_le_right⟩)
  invFun p := p.1.val ⊔ p.2.val
  left_inv z := by change z ⊓ a ⊔ z ⊓ b = z; rw [← inf_sup_left, h.sup_eq_top, inf_top_eq]
  right_inv p := by
    apply Prod.ext <;> apply Subtype.ext
    · change (p.1.val ⊔ p.2.val) ⊓ a = p.1.val
      rw [inf_sup_right, inf_eq_left.mpr p.1.property,
        (h.disjoint.symm.mono_left p.2.property).eq_bot, sup_bot_eq]
    change (p.1.val ⊔ p.2.val) ⊓ b = p.2.val
    rw [inf_sup_right, inf_eq_left.mpr p.2.property,
      (h.disjoint.mono_left p.1.property).eq_bot, bot_sup_eq]
  map_rel_iff' := by
    intro x y
    change x ⊓ a ≤ y ⊓ a ∧ x ⊓ b ≤ y ⊓ b ↔ x ≤ y
    refine ⟨fun s => ?_, fun le => ⟨inf_le_inf_right _ le, inf_le_inf_right _ le⟩⟩
    simpa only [← inf_sup_left, h.sup_eq_top, inf_top_eq] using sup_le_sup s.1 s.2

theorem splitAt_left (h : IsCompl a b) : splitAt h a = (⊤, ⊥) := by
  apply Prod.ext <;> apply Subtype.ext
  · exact inf_idem a
  exact h.inf_eq_bot

end Order

namespace SigmaSublocale
variable {X : Type*} [SigmaFrame X] {A B : SigmaSublocale X}

/-- The two factors are themselves sublocale lattices. -/
noncomputable def splitAt (h : IsCompl A B) : SigmaSublocale X ≃o
    SigmaSublocale A.Quotient × SigmaSublocale B.Quotient :=
  (Order.splitAt h).trans ((comapOrderIso A).symm.prodCongr (comapOrderIso B).symm)

theorem splitAt_left (h : IsCompl A B) : splitAt h A = (⊤, ⊥) := by
  rw [splitAt, OrderIso.trans_apply, Order.splitAt_left]
  exact Prod.ext (comapOrderIso A).symm.map_top (comapOrderIso B).symm.map_bot

end SigmaSublocale
