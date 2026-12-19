/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.Tonelli
import LocaleLean.Integration.LayerCantor
import LocaleLean.Integration.RandomCantorPoint

/-! # Two independent coin streams on a product with no points

Pay once if the first stream's first head is odd or the second stream
starts tails. Both orders of integration give 5/6.
-/

open SigmaFrame SigmaFrame.Tensor SigmaValuation
open LocaleLean LocaleLean.Integration LowerFunction
open scoped ENNReal LocaleIntegral

namespace CantorSpace
noncomputable section

open Classical in
theorem randomProduct_no_points : IsEmpty (Point (RandomOpens ⊗σ RandomOpens)) :=
  ⟨fun x => randomOpens_no_points.false (x.comp inl)⟩

open Classical in
/-- Either stream can trigger the single payment. -/
def eitherWins : RandomOpens ⊗σ RandomOpens :=
  tmul randomOddHeads.elt ⊤ ⊔ tmul ⊤ (randomMap tailsBonus.elt)

open Classical in
theorem eitherWins_probability :
    (randomValuation ⊗ᵥ randomValuation) eitherWins = ENNReal.ofReal (5 / 6) := by
  let ρ := randomValuation ⊗ᵥ randomValuation
  have h := ρ.modular (tmul randomOddHeads.elt ⊤) (tmul ⊤ (randomMap tailsBonus.elt))
  rw [tmul_inf_tmul, inf_top_eq, top_inf_eq] at h
  change ρ _ + ρ _ = ρ eitherWins + ρ (tmul randomOddHeads.elt (randomMap tailsBonus.elt)) at h
  unfold ρ at h
  rw [prod_tmul, prod_tmul, prod_tmul, IsProbabilityValuation.measure_top, one_mul, mul_one,
    randomOddHeads_probability, randomValuation_map, tailsBonus_probability,
    ← ENNReal.ofReal_mul (by norm_num)] at h
  apply (ENNReal.add_left_inj ENNReal.ofReal_ne_top).mp
  rw [← h, ← ENNReal.ofReal_add (by norm_num) (by norm_num),
    ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

open Classical in
/-- The two ways of counting the winning region on the pointless product. -/
theorem eitherWins_tonelli :
    (∫ₗ innerIntegral randomValuation (𝟙ₒ eitherWins) ∂randomValuation) = ENNReal.ofReal (5 / 6) ∧
    (∫ₗ innerIntegral randomValuation ((𝟙ₒ eitherWins).pullback swap) ∂randomValuation) =
      ENNReal.ofReal (5 / 6) := by
  rw [← tonelli, layerIntegral_innerIntegral, layerIntegral_indicator, eitherWins_probability]
  exact ⟨rfl, rfl⟩

end
end CantorSpace
