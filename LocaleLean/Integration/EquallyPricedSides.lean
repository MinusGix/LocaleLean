/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.CoinIntervals
import LocaleLean.Integration.SeparateBoundaries

/-! # Separating equal-price copies of the two sides

Any regular region of the coin can be matched to a clopen of equal
price. The two lower intervals are isomorphic by a map respecting
all prices. Do this on both sides of an event.
-/

open scoped ENNReal
open Order SigmaValuation SigmaSublocale LocaleLean.Integration
noncomputable section
namespace CantorSpace.NullPieces
open NoAlarm
local notation "X" => RandomOpens
local notation "L" => SigmaSublocale RandomOpens
local notation "μ" => randomValuation
local notation "p" => randomValuation.outerSub
namespace Separation
variable {R S T U V : SigmaSublocale RandomOpens}

theorem finite (Z : L) : p Z ≠ ∞ :=
  ne_top_of_le_ne_top ((μ).measure_ne_top _) ((μ).outerSub_le_top Z)

theorem complement (Z : L) : p Z + p (￢Z) = p ⊤ := by
  have z := (Random.null_iff_rare μ random_fitted randomValuation_faithful _).mpr
    (rare_boundary Z)
  rw [(μ).outerSub_modular random_fitted,sup_hnot_self,z,add_zero]

theorem match_price (R : L) :
    ∃ u : Clopen X, p (openSub u.elt) = p R ∧ p (closedSub u.elt) = p (￢R) := by
  obtain ⟨u,_,k⟩ := ClopenCuts.cut randomValuation_faithful random_clopen_cover no_atoms
    ⊤ (s := (p R).toReal) ENNReal.toReal_nonneg
    (ENNReal.toReal_mono ((μ).measure_ne_top _) ((μ).outerSub_le_top R))
  have a : p (openSub u.elt) = p R := by
    rw [outerSub_openSub]
    exact (ENNReal.toReal_eq_toReal_iff' ((μ).measure_ne_top _) (finite _)).mp k
  refine ⟨u,a,(ENNReal.add_right_inj (finite R)).mp ?_⟩
  rw [complement,← a,← (openSub_isCompl_closedSub _).hnot_eq,complement]

def lower (R : L) : Set.Iic R ≃o Set.Icc ⊥ R where
  toFun x := ⟨_,bot_le,x.property⟩
  invFun x := ⟨_,x.property.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

theorem copies (r : ￢￢R = R) (n : R ≠ ⊥) :
    ∃ e : Set.Iic R ≃o L, ∀ x, p (e x) = p x.val / p R := by
  have h : CopyInterval ⊥ R := by
    refine ⟨bot_lt_iff_ne_bot.mpr n,?_,le_sup_of_le_right r.ge⟩
    rw [relative_iff_gdelta random_fitted]
    exact ⟨⊥,gdelta_of_complemented random_fitted ⟨⊤,isCompl_bot_top⟩,by simp⟩
  obtain ⟨_,e,_,k⟩ := h.priced
  exact ⟨(lower R).trans e,fun x => by
    rw [OrderIso.trans_apply,k,outerSub_bot,tsub_zero,tsub_zero]; rfl⟩

theorem side (r : ￢￢R = R) (u : ￢￢U = U) (n : R ≠ ⊥) (m : p U = p R) :
    ∃ e : Set.Iic R ≃o Set.Iic U, ∀ x, p (e x).val = p x.val := by
  have a := Random.positive_of_noRareFactor μ random_fitted _
    randomValuation_faithful n (noRareFactor_regular r)
  have t : U ≠ ⊥ := fun q => a (m.symm.trans (q ▸ outerSub_bot μ))
  obtain ⟨e,k⟩ := copies r n
  obtain ⟨f,h⟩ := copies u t
  refine ⟨e.trans f.symm,fun x => ?_⟩
  have b := h (f.symm (e x))
  rw [f.apply_symm_apply,k,m] at b
  exact (ENNReal.div_mul_cancel a (finite R)).symm.trans
    ((congrArg (fun v => v * p R) b.symm).trans (ENNReal.div_mul_cancel a (finite R)))

theorem sides (r : ￢￢R = R) (n : R ⊓ ￢R ≠ ⊥) :
    ∃ (u : Clopen X) (e : Set.Iic R ≃o Set.Iic (openSub u.elt))
      (f : Set.Iic (￢R) ≃o Set.Iic (closedSub u.elt)),
      (∀ x, p (e x).val = p x.val) ∧ (∀ y, p (f y).val = p y.val) := by
  obtain ⟨u,a,b⟩ := match_price R
  have c := openSub_isCompl_closedSub u.elt
  obtain ⟨e,k⟩ := side r (by rw [c.hnot_eq,c.symm.hnot_eq])
    (fun t => n (by rw [t,bot_inf_eq])) a
  obtain ⟨f,h⟩ := side (hnot_hnot_hnot R) (by rw [c.symm.hnot_eq,c.hnot_eq])
    (fun t => n (by rw [t,inf_bot_eq])) b
  exact ⟨u,e,f,k,h⟩

end Separation
end CantorSpace.NullPieces
end
