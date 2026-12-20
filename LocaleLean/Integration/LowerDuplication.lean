/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.SeparationMap

/-! # The lower interval under a separated common part

The image of any part lying on both sides consists of two disjoint
copies. Its interval of subregions is the product of the two
original intervals, with the old subregions embedded diagonally.
-/

open Order
noncomputable section
namespace Order.Separate
variable {L M : Type*} [Coframe L] [Coframe M] {R S : L} {U V : M}
  (e : Set.Iic R ≃o Set.Iic U) (f : Set.Iic S ≃o Set.Iic V)
variable (c : IsCompl U V) {B : L} (r : B ≤ R) (s : B ≤ S)

include c in
theorem left_le {z : M} (a : z ≤ split e f B) : part e.symm z ≤ B :=
  (part_mono e.symm a).trans ((left e f c _).le.trans inf_le_left)

include c in
theorem right_le {z : M} (a : z ≤ split e f B) : part f.symm z ≤ B :=
  (part_mono f.symm a).trans ((right e f c _).le.trans inf_le_left)

def below (c : IsCompl U V) (r : B ≤ R) (s : B ≤ S) :
    Set.Iic (split e f B) ≃o Set.Iic B × Set.Iic B where
  toFun z := (⟨_,left_le e f c z.property⟩,⟨_,right_le e f c z.property⟩)
  invFun z := ⟨_,sup_le_sup (part_mono e z.1.property) (part_mono f z.2.property)⟩
  left_inv z := Subtype.ext (by
    change part e (part e.symm z.val) ⊔ part f (part f.symm z.val) = z.val
    rw [redo,redo,← inf_sup_left,c.sup_eq_top,inf_top_eq])
  right_inv z := by
    apply Prod.ext
    · apply Subtype.ext
      change part e.symm (part e z.1.val ⊔ part f z.2.val) = z.1.val
      rw [undo_join e (part_le _ _) c.disjoint,undo,inf_eq_left.mpr (z.1.property.trans r)]
    apply Subtype.ext
    change part f.symm (part e z.1.val ⊔ part f z.2.val) = z.2.val
    rw [sup_comm,undo_join f (part_le _ _) c.symm.disjoint,undo,
      inf_eq_left.mpr (z.2.property.trans s)]
  map_rel_iff' := by
    intro x y
    change part e.symm x.val ≤ part e.symm y.val ∧ part f.symm x.val ≤ part f.symm y.val ↔
      x.val ≤ y.val
    refine ⟨fun l => ?_,fun h => ⟨part_mono _ h,part_mono _ h⟩⟩
    have h := sup_le_sup (part_mono e l.1) (part_mono f l.2)
    simpa only [redo,← inf_sup_left,c.sup_eq_top,inf_top_eq] using h

theorem diagonal (x : Set.Iic B) :
    below e f c r s ⟨_,split_mono e f x.property⟩ = (x,x) := by
  exact Prod.ext
    (Subtype.ext ((left e f c _).trans (inf_eq_left.mpr (x.property.trans r))))
    (Subtype.ext ((right e f c _).trans (inf_eq_left.mpr (x.property.trans s))))

end Order.Separate
end
