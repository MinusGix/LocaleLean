/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.LayerComparison
import LocaleLean.Integration.LayerDensity
import LocaleLean.Integration.FirstHeads

/-! # First heads, before and after taking the random quotient -/

open SigmaCompleteLattice LocaleLean LocaleLean.Integration LowerFunction
open scoped ENNReal

namespace CantorSpace
open SigmaValuation

/-- Pay only for a first head on one of the first n odd-numbered tosses. -/
noncomputable def oddBet (n : ℕ) : LowerFunction (TopologicalSpace.Opens (ℕ → Bool)) :=
  indicator (partialSup (fun k => (firstHeads (2 * k)).elt) n)

theorem oddBet_mono : Monotone oddBet := fun _ _ h =>
  indicator_le_indicator_iff.mpr (partialSup_mono _ h)

theorem oddBet_limit : supSeq oddBet = indicator oddHeads := by
  unfold oddHeads
  rw [σSup_eq_σSup_partialSup, indicator_supSeq]
  rfl

/-- The lower-real observable on the original space becomes the ordinary
two-sided continuous indicator on the quotient. -/
theorem oddBet_pullback :
    (supSeq oddBet).pullback randomMap = (NonnegFunction.char randomOddHeads).toLower := by
  rw [oddBet_limit, pullback_indicator, NonnegFunction.toLower_char]
  rfl

theorem oddBet_integral (n : ℕ) :
    layerIntegral cantorValuation (oddBet n) =
      ∑ k ∈ Finset.range n, (2⁻¹ : ℝ≥0∞) ^ (2 * k + 1) := by
  rw [oddBet, layerIntegral_indicator, cantorValuation.map_partialSup_eq_sum
    (fun i j h => firstHeads_disjoint (by omega))]
  simp_rw [firstHeads_probability]

/-- Monotone convergence reaches the same answer as the quotient calculation. -/
theorem oddBet_iSup :
    (⨆ n, layerIntegral cantorValuation (oddBet n)) = ENNReal.ofReal (2 / 3) := by
  rw [← layerIntegral_supSeq cantorValuation oddBet_mono,
    ← layerIntegral_pullback cantorValuation randomValuation randomMap (fun _ => rfl),
    oddBet_pullback, NonnegFunction.toLower_char, layerIntegral_indicator,
    randomOddHeads_probability]

/-- A second bet pays one coin if the very first toss is tails. -/
def tailsBonus := cylinder {0} (fun _ => false)

theorem tailsBonus_probability :
    cantorValuation tailsBonus.elt = ENNReal.ofReal ((2 : ℝ)⁻¹) := by
  rw [tailsBonus, cylinder_probability, Finset.card_singleton, pow_one,
    ENNReal.ofReal_inv_of_pos (by norm_num)]
  norm_num

/-- At least one of the bets pays, even on the all-tails run. -/
theorem oddHeads_sup_tailsBonus : oddHeads ⊔ tailsBonus.elt = ⊤ := by
  apply top_le_iff.mp
  intro x _
  cases h : x 0 with
  | false => exact Or.inr (by simp [tailsBonus, h])
  | true =>
    have hm : x ∈ (firstHeads 0).elt := mem_firstHeads.mpr ⟨h, by simp⟩
    exact Or.inl (le_σSup (fun k => (firstHeads (2 * k)).elt) 0 hm)

/-- The two bets are dependent. Their expectations still add. -/
theorem oddHeads_bonus_integral :
    layerIntegral cantorValuation (indicator oddHeads + indicator tailsBonus.elt) =
      ENNReal.ofReal (7 / 6) := by
  have h : cantorValuation oddHeads = ENNReal.ofReal (2 / 3) := randomOddHeads_probability
  rw [layerIntegral_add, layerIntegral_indicator, layerIntegral_indicator, h,
    tailsBonus_probability,
    ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

/-- The overlap accounts for the second coin. -/
theorem oddHeads_inf_tailsBonus :
    cantorValuation (oddHeads ⊓ tailsBonus.elt) = ENNReal.ofReal (1 / 6) := by
  have h := oddHeads_bonus_integral
  rw [layerIntegral_add, layerIntegral_indicator, layerIntegral_indicator,
    cantorValuation.modular, oddHeads_sup_tailsBonus, IsProbabilityValuation.measure_top] at h
  apply (ENNReal.add_right_inj ENNReal.one_ne_top).mp
  rw [h, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

open scoped LocaleIntegral

/-- After observing tails, retain exactly those runs and double their weight. -/
noncomputable def tailsDensity : 𝓛₊ (TopologicalSpace.Opens (ℕ → Bool)) :=
  2 * 𝟙ₒ tailsBonus.elt

theorem tailsDensity_mass : (∫ₗ tailsDensity ∂cantorValuation) = 1 := by
  rw [tailsDensity, two_mul, layerIntegral_add, layerIntegral_indicator, tailsBonus_probability,
    ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

instance : IsProbabilityValuation (tailsDensity •ₗ cantorValuation) :=
  ⟨(layerValuation_top _ _).trans tailsDensity_mass⟩

/-- The conditional chance of an odd first head falls from 2/3 to 1/3. -/
theorem oddHeads_given_tails :
    (∫ₗ 𝟙ₒ oddHeads ∂(tailsDensity •ₗ cantorValuation)) = ENNReal.ofReal (1 / 3) := by
  rw [layerIntegral_density, tailsDensity, mul_assoc, indicator_mul_indicator, inf_comm,
    two_mul, layerIntegral_add, layerIntegral_indicator, oddHeads_inf_tailsBonus,
    ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

/-- The same change of density and payoff on the pointless random quotient. -/
theorem randomOddHeads_given_tails :
    (∫ₗ 𝟙ₒ randomOddHeads.elt ∂(tailsDensity.pullback randomMap •ₗ randomValuation)) =
      ENNReal.ofReal (1 / 3) := by
  change (∫ₗ 𝟙ₒ (randomMap oddHeads) ∂(tailsDensity.pullback randomMap •ₗ randomValuation)) = _
  rw [← pullback_indicator,
    layerIntegral_density_pullback cantorValuation randomValuation randomMap randomValuation_map,
    oddHeads_given_tails]

end CantorSpace
