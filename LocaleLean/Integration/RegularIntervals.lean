/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.RegularMeets
import LocaleLean.Integration.IntervalSupport

/-! # Regularity inside a regular carrier

For any smaller region, ambient regularity agrees with being a
relative supplement in the lower interval. Hence an isomorphism
between two such intervals carries ambient regulars to regulars.
-/

open Order
noncomputable section
namespace Order
variable {L M : Type*} [Coframe L] [Coframe M] {A B R S T U V : L} {W : M}

theorem regular_iff_least (r : ￢￢R = R) (x : Set.Iic R) :
    ￢￢x.val = x.val ↔ ∃ y : Set.Iic R, IsLeast {z | y ⊔ z = ⊤} x := by
  constructor
  · intro h
    let y : Set.Iic R := ⟨R ⊓ ￢x.val,inf_le_left⟩
    refine ⟨y,?_,fun z t => ?_⟩
    · apply Subtype.ext
      change (R ⊓ ￢x.val) ⊔ x.val = R
      rw [sup_inf_right,hnot_sup_self,inf_top_eq,sup_eq_left.mpr x.property]
    have l : R ≤ (R ⊓ ￢x.val) ⊔ z.val :=
      (congrArg Subtype.val (show y ⊔ z = ⊤ from t)).ge
    apply h.ge.trans
    rw [hnot_le_iff_codisjoint_right,codisjoint_iff]
    exact top_unique ((hnot_sup_self x.val).ge.trans (sup_le le_sup_left
      (x.property.trans (l.trans (sup_le_sup inf_le_right le_rfl)))))
  rintro ⟨y,k,t⟩
  have u : R ≤ y.val ⊔ x.val := (congrArg Subtype.val (show y ⊔ x = ⊤ from k)).ge
  have eq : x.val = R \ y.val := by
    refine le_antisymm (t (show (⟨R \ y.val,sdiff_le⟩ : Set.Iic R) ∈ _ from ?_))
      (sdiff_le_iff.mpr u)
    apply Subtype.ext
    exact (sup_comm _ _).trans (sdiff_sup_cancel y.property)
  rw [eq]
  exact sdiff_regular_iff.mpr (le_sup_of_le_right r.ge)

theorem regular_map_iic (e : Set.Iic R ≃o Set.Iic W) (r : ￢￢R = R) (w : ￢￢W = W)
    (x : Set.Iic R) (h : ￢￢x.val = x.val) : ￢￢(e x).val = (e x).val := by
  obtain ⟨y,t,k⟩ := (regular_iff_least r x).mp h
  refine (regular_iff_least w (e x)).mpr ⟨e y,?_,fun z m => ?_⟩
  · change e y ⊔ e x = ⊤
    rw [← e.map_sup,show y ⊔ x = ⊤ from t,e.map_top]
  apply e.le_symm_apply.mp
  apply k
  change y ⊔ e.symm z = ⊤
  apply e.injective
  rw [e.map_sup,e.apply_symm_apply,e.map_top]
  exact m

theorem iic_inf {ι : Type*} [Nonempty ι] (x : ι → Set.Iic R) :
    (⨅ i, x i).val = ⨅ i, (x i).val := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  rw [Set.Iic.coe_iInf,inf_eq_right.mpr ((iInf_le _ i).trans (x i).property)]

theorem iic_meets {ι : Type*} [Nonempty ι] (e : Set.Iic R ≃o Set.Iic W)
    (r : ￢￢R = R) (w : ￢￢W = W) (x : ι → Set.Iic R) (k : ∀ i, ￢￢(x i).val = (x i).val) :
    RegularMeet ι (e (⨅ i, x i)).val :=
  ⟨fun i => (e (x i)).val,fun i => regular_map_iic e r w (x i) (k i),
    by rw [e.map_iInf,iic_inf]⟩

end Order
end
