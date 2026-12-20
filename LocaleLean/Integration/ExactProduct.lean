/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.CutSupport

/-! # Exact elements of the product interval form a restricted product -/

open Order Cardinal SigmaSublocale
universe u
noncomputable section
namespace Order.CutFamily
variable {X : Type u} [SigmaFrame X] {Y Z : SigmaSublocale X} {ι : Type u}
  (f : CutFamily Y ι)
local notation "L" => SigmaSublocale X

/-- On each component the region is exact, and only countably many
components take values different from the whole component. -/
def supported (z : ∀ i, Set.Iic (f.piece i)) : Prop :=
  (∀ i, (z i).val.IsGDelta) ∧ {i | z i ≠ ⊤}.Countable

theorem absolute_at {κ : Cardinal.{u}} (a : ℵ₀ ≤ κ) (y : MeetBound κ Y)
    (x : Set.Icc f.rest Y) :
    MeetBound κ x.val ↔ #(f.missed x.val) ≤ κ ∧
      ∀ i, MeetBound κ (f.project x i).val := by
  have p (i) : MeetBound κ (f.piece i) := by
    have d : MeetBound κ (f.test i).elt :=
      (MeetBound.countable.mpr (HasCountableMeetWitness.of_dual
        (Frame.IsLindelofElem.of_isCompl_of_isLindelof
          (f.test i).isCompl'.dual isLindelof_sigmaSublocale_dual))).mono a
    exact y.trans ⟨⟨_,le_rfl,inf_le_left⟩,rfl,d.cut rfl⟩ a
  have k : MeetBound κ x.val ↔ IntervalBound κ x.val Y :=
    ⟨fun z => z.interval x.property.2,fun z => y.trans z a⟩
  rw [k,f.coordinate_bound x a]
  exact and_congr_right fun _ => forall_congr' fun i =>
    ⟨fun z => (p i).trans z a,fun z => z.interval (f.project x i).property⟩

variable (fit : IsFitted X) (y : Y.IsGDelta)
include fit y

theorem exact_iff (x : Set.Icc f.rest Y) :
    x.val.IsGDelta ↔ f.supported (f.product x) := by
  rw [gdelta_iff fit,f.absolute_at le_rfl ((gdelta_iff fit).mp y),← f.support_project x]
  simp only [supported,gdelta_iff fit,mk_le_aleph0_iff,Set.countable_coe_iff]
  exact and_comm

def exactProduct (fit : IsFitted X) (y : Y.IsGDelta) :
    {x : Set.Icc f.rest Y // x.val.IsGDelta} ≃o
      {z : ∀ i, Set.Iic (f.piece i) // f.supported z} where
  toFun x := ⟨_,(f.exact_iff fit y x.val).mp x.property⟩
  invFun z := ⟨_,(f.exact_iff fit y (f.product.symm z.val)).mpr
    ((f.product.apply_symm_apply _).symm ▸ z.property)⟩
  left_inv _ := Subtype.ext (f.product.symm_apply_apply _)
  right_inv _ := Subtype.ext (f.product.apply_symm_apply _)
  map_rel_iff' := f.product.le_iff_le

end Order.CutFamily
end
