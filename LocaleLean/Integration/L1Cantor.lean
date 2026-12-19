/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.L1Random
import LocaleLean.Integration.L1Tests
import LocaleLean.Integration.ConverseFubini
import LocaleLean.Integration.NoAlarm

/-! # The cost of realizing a signed class by a continuous coin game -/

namespace CantorSpace
open LocaleLean LocaleLean.Integration SigmaFrame SigmaValuation
open scoped LocaleIntegral ENNReal
noncomputable section
local instance : DecidableEq RandomOpens := Classical.typeDecidableEq _

def firstHeadTickets : GeometricTickets randomValuation where
  cell := RareBlocks.cell
  cover := RareBlocks.cells_cover
  disjoint := by
    intro i j h
    apply disjoint_iff.mpr
    rw [RareBlocks.cell, RareBlocks.cell, ← randomMap.map_inf,
      (firstHeads_disjoint h).eq_bot, randomMap.map_bot]
  mass := firstHeads_probability

theorem converse_fubini (s : SignedLayer randomValuation) {r : ℝ} (hr : ‖s‖ < r) :
    ∃ F : Reals.C (RandomOpens ⊗σ RandomOpens),
      ∃ h : LayerIntegrable (randomValuation ⊗ᵥ randomValuation) F,
        signedInnerIntegral h = s ∧
        (∫ₗ (NonnegFunction.abs F).toLower ∂(randomValuation ⊗ᵥ randomValuation)).toReal < r :=
  (s.norm_lt_iff_game random_clopen_cover firstHeadTickets r).mp hr

theorem converse_lower (f : 𝓛₊ RandomOpens) (hf : (∫ₗ f ∂randomValuation) ≠ ⊤) :
    ∃ F : NonnegFunction (RandomOpens ⊗σ RandomOpens),
      innerIntegral randomValuation F.toLower = f :=
  firstHeadTickets.average random_clopen_cover randomValuation_faithful f hf

namespace NoAlarm

theorem norm_eq_price : ‖prize‖ = prize.integral := by
  apply SignedLayer.norm_of_monotone random_clopen_cover
  intro U V h
  rw [prize, closedIndicator_integralOn, closedIndicator_integralOn]
  exact ENNReal.toReal_mono
    (ne_top_of_le_ne_top (randomValuation.measure_ne_top V)
      (randomValuation.restrictClosed_le alarm V))
    ((randomValuation.restrictClosed alarm).mono h)

/-- A non-strict budget at the norm can fail for every auxiliary draw. -/
theorem norm_lt_game_cost {Y : Type} [SigmaFrame Y] [DecidableEq Y]
    {ν : SigmaValuation Y} {F : Reals.C (RandomOpens ⊗σ Y)}
    (h : LayerIntegrable (randomValuation ⊗ᵥ ν) F) (he : signedInnerIntegral h = prize) :
    ‖prize‖ < (∫ₗ (NonnegFunction.abs F).toLower ∂(randomValuation ⊗ᵥ ν)).toReal := by
  have pos := ENNReal.toReal_pos (game_loss_pos h he).ne' h.parts.neg_fin
  rw [norm_eq_price, ← he, integral_signedInnerIntegral, signedLayerIntegral,
    SignedLayer.integral_mk, ← SignedLayer.variation_parts h,
    h.parts.variation_of_disjoint h.disjoint_parts, IntegrablePair.cost,
    ENNReal.toReal_add h.parts.pos_fin h.parts.neg_fin]
  have loss : 0 < (∫ₗ h.parts.neg ∂(randomValuation ⊗ᵥ ν)).toReal := pos
  linarith

theorem sharp_budget (r : ℝ) :
    (∃ F : Reals.C (RandomOpens ⊗σ RandomOpens),
      ∃ h : LayerIntegrable (randomValuation ⊗ᵥ randomValuation) F,
        signedInnerIntegral h = prize ∧
        (∫ₗ (NonnegFunction.abs F).toLower ∂(randomValuation ⊗ᵥ randomValuation)).toReal ≤ r)
      ↔ prize.integral < r := by
  rw [← norm_eq_price]
  constructor
  · rintro ⟨_, h, he, le⟩
    exact (norm_lt_game_cost h he).trans_le le
  · intro hr
    obtain ⟨F, h, he, lt⟩ := converse_fubini prize hr
    exact ⟨F, h, he, lt.le⟩

end NoAlarm
end
end CantorSpace
