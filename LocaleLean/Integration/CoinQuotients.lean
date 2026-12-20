/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.SliceLogic
import LocaleLean.Integration.IntervalLaws

/-! # Measured coin presentation of an arbitrary quotient map

For a map out of the fair coin with surjective pullback, a
nonempty regular support permits normalization of the price
on the support. For a countably based clopen-generated target
we can then identify that target with the coin.
-/

open Order Order.IsCoframeMap SigmaCompleteLattice SigmaValuation SigmaSublocale
open LocaleLean.Integration
open scoped ENNReal
noncomputable section
namespace CantorSpace.NullPieces
open NoAlarm FiniteLaw
local notation "X" => RandomOpens
local notation "L" => SigmaSublocale RandomOpens
local notation "μ" => randomValuation
namespace Quotients

def reference : FiniteLaw X := ⟨μ,inferInstance⟩

theorem faithful : Random.IsFaithful reference.val := randomValuation_faithful

theorem universal : UniversalExtension X := UniversalExtension.fitted random_fitted

theorem cost (Z : L) : reference.price Z = (μ).outerSub Z :=
  (reference.ordinary_iff.mpr (reference.val.approximate_of_fitted random_fitted) Z).symm

variable {Y : Type*} [SigmaFrame Y] {F : SigmaSublocale RandomOpens → SigmaSublocale Y}
  (m : IsCoframeMap F) (o : Function.Surjective F)
  (n : support F ≠ ⊥) (r : ￢￢(support F) = support F)

include r n in
theorem positive : (μ).outerSub (support F) ≠ 0 :=
  Random.positive_of_noRareFactor μ random_fitted _ randomValuation_faithful n
    (noRareFactor_regular r)

include m o n r in
theorem normalized :
    ∃ ν : FiniteLaw Y, Random.IsFaithful ν.val ∧ ν ⊤ = 1 ∧
      ∀ Z, ν.price (F Z) = (μ).outerSub (support F ⊓ Z) / (μ).outerSub (support F) := by
  obtain ⟨ρ,k,t⟩ := supported_faithful m o faithful (universal _) r
  have d : ρ ⊤ = (μ).outerSub (support F) :=
    (ρ.transport_top m).symm.trans ((congrArg (fun η : FiniteLaw X => η ⊤) t).trans (cost _))
  have p := positive n r
  have a : ρ ⊤ ≠ 0 := d.trans_ne p
  have fin := ENNReal.inv_ne_top.mpr a
  have pos := ENNReal.inv_ne_zero.mpr (ρ.ne_top ⊤)
  refine ⟨ρ.scale _ fin,?_,?_,fun Z => ?_⟩
  · rw [← carrier_top,carrier_scale _ fin pos,carrier_top]
    exact k
  · rw [scale_apply,ENNReal.inv_mul_cancel a (ρ.ne_top _)]
  rw [price_scale _ fin pos,← transport_price m,t,price_part,cost,d,mul_comm,div_eq_mul_inv]

variable (b : X →σ Y) (q : Function.Surjective (pullback b))
  (g : ClopenGenerated Y) (base : SigmaFrame.HasCountableBasis Y)
  (a : support (pullback b) ≠ ⊥) (s : ￢￢(support (pullback b)) = support (pullback b))

include q g base a s in
theorem as_coin :
    ∃ e : Y ≃o X, ∀ Z, (μ).outerSub (e.sublocales (pullback b Z)) =
      (μ).outerSub (support (pullback b) ⊓ Z) / (μ).outerSub (support (pullback b)) := by
  obtain ⟨ν,f,t,c⟩ := normalized (coframe_pullback b) q a s
  obtain ⟨e,h⟩ := ClopenCuts.classification f randomValuation_faithful
    (t.trans IsProbabilityValuation.measure_top.symm) (no_atom_of_coin_map b) no_atoms
    base random_basis g random_clopen_cover
  let u := IsCoframeMap.of_iso e.sublocales
  have w : reference.transport u = ν := by
    ext y
    rw [transport_apply,e.sublocales_open,price_open]
    exact (h y).symm
  exact ⟨e,fun Z => (cost _).symm.trans ((reference.transport_price u _).symm.trans
    (by rw [w]; exact c Z))⟩

theorem action (e : Y ≃o X) (Z : L) :
    pullback (e.toSigmaFrameHom.comp b) Z = e.sublocales (pullback b Z) := by
  have l : pullback e.toSigmaFrameHom = e.sublocales :=
    Observable.coframe_ext (coframe_pullback _) (IsCoframeMap.of_iso e.sublocales)
      fun y => (pullback_openSub _ _).trans (e.sublocales_open y).symm
  rw [pullback_comp,l]

end Quotients
end CantorSpace.NullPieces
end
