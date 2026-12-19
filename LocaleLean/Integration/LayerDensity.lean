/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.LayerAdd
import LocaleLean.Integration.Notation
import LocaleLean.LowerReals.Mul

/-! # Integration against a lower-real density

Weighting by f sends each open U to the integral of f over U. Products of
rational open steps multiply their heights and intersect their opens. Two
applications of increasing approximation extend this calculation to all
lower functions, even for infinite valuations on pointless σ-locales.
-/

namespace LocaleLean.Integration
open LowerFunction
open scoped ENNReal LocaleIntegral
variable {X : Type*} [SigmaFrame X] (μ : SigmaValuation X)

/-- Multiply by a rational payment on an open. -/
theorem layerIntegral_step_mul {c : ℚ} (hc : 0 ≤ c) (U : X) (f : 𝓛₊ X) :
    (∫ₗ step c U * f ∂μ) = ENNReal.ofReal (c : ℝ) * (∫ₗ[U] f ∂μ) := by
  induction f using LowerFunction.induction_on with
  | zero => simp
  | add_step g d V hd ih =>
    rw [mul_add, layerIntegral_add, ih, step_mul_step hc, layerIntegral_step,
      layerIntegral_add_step _ _ hd, mul_add, SigmaValuation.restrict_apply,
      Rat.cast_mul, ENNReal.ofReal_mul (by exact_mod_cast hc), mul_assoc]
  | limit g hg ih =>
    have hm : Monotone (fun n => step c U * g n) := fun _ _ h => mul_mono le_rfl (hg h)
    rw [mul_supSeq, layerIntegral_supSeq μ hm, layerIntegral_supSeq _ hg, ENNReal.mul_iSup]
    exact iSup_congr ih

/-- Constant rational scaling, with negative constants clipped to zero. -/
theorem layerIntegral_ofRat_mul (c : ℚ) (f : 𝓛₊ X) :
    (∫ₗ ofRat c * f ∂μ) = ENNReal.ofReal (c : ℝ) * (∫ₗ f ∂μ) := by
  rcases le_total 0 c with h | h
  · change (∫ₗ step c ⊤ * f ∂μ) = _
    rw [layerIntegral_step_mul μ h]
    exact congrArg _ (layerValuation_top μ f)
  · have hz : (ofRat c : 𝓛₊ X) = 0 := by
      ext q
      rw [ofRat, step_above, zero_above]
      split
      · rfl
      next hq => rw [ite_eq_right (not_lt.mpr (h.trans (le_of_not_gt hq)))]
    rw [hz, zero_mul, layerIntegral_zero, ENNReal.ofReal_of_nonpos (by exact_mod_cast h), zero_mul]

@[simp] theorem layerIntegral_indicator_mul (U : X) (f : 𝓛₊ X) :
    (∫ₗ 𝟙ₒ U * f ∂μ) = ∫ₗ[U] f ∂μ := by
  simpa [indicator] using layerIntegral_step_mul μ zero_le_one U f

@[simp] theorem layerIntegral_mul_indicator (f : 𝓛₊ X) (U : X) :
    (∫ₗ f * 𝟙ₒ U ∂μ) = ∫ₗ[U] f ∂μ := by
  rw [mul_comm, layerIntegral_indicator_mul]

@[simp] theorem layerIntegral_one : (∫ₗ (1 : 𝓛₊ X) ∂μ) = μ ⊤ :=
  layerIntegral_indicator μ ⊤

@[simp] theorem layerValuation_one : (1 : 𝓛₊ X) •ₗ μ = μ := by
  ext U
  rw [layerValuation_apply, layerIntegral_one, SigmaValuation.restrict_apply, inf_top_eq]

theorem layerValuation_restrict (f : 𝓛₊ X) (U : X) :
    (f •ₗ μ).restrict U = f •ₗ μ.restrict U := by
  ext V
  simp only [SigmaValuation.restrict_apply, layerValuation_apply, layerIntegral, inf_assoc]

/-- Change of density on an arbitrary σ-frame. -/
theorem layerIntegral_density (f g : 𝓛₊ X) :
    (∫ₗ g ∂(f •ₗ μ)) = ∫ₗ f * g ∂μ := by
  induction g using LowerFunction.induction_on with
  | zero => simp
  | add_step g c U hc ih =>
    rw [layerIntegral_add_step _ _ hc, ih, mul_add, layerIntegral_add,
      mul_comm f (step c U), layerIntegral_step_mul μ hc, layerValuation_apply]
  | limit g hg ih =>
    have hm : Monotone (fun n => f * g n) := fun _ _ h => mul_mono le_rfl (hg h)
    rw [mul_supSeq, layerIntegral_supSeq μ hm, layerIntegral_supSeq _ hg]
    exact iSup_congr ih

/-- The same identity on an arbitrary open region. -/
theorem layerIntegralOn_density (U : X) (f g : 𝓛₊ X) :
    (∫ₗ[U] g ∂(f •ₗ μ)) = ∫ₗ[U] f * g ∂μ := by
  rw [layerValuation_restrict, layerIntegral_density]

/-- Successive reweightings multiply the densities. -/
theorem layerValuation_density (f g : 𝓛₊ X) :
    g •ₗ (f •ₗ μ) = (f * g) •ₗ μ := by
  ext U
  exact layerIntegralOn_density μ U f g

theorem layerValuation_density_comm (f g : 𝓛₊ X) :
    g •ₗ (f •ₗ μ) = f •ₗ (g •ₗ μ) := by
  rw [layerValuation_density, layerValuation_density, mul_comm]

/-- A measure-preserving map also transports a density and its integrand together. -/
theorem layerIntegral_density_pullback {Y : Type*} [SigmaFrame Y] (ν : SigmaValuation Y)
    (h : X →σ Y) (hm : ∀ U, ν (h U) = μ U) (f g : 𝓛₊ X) :
    (∫ₗ g.pullback h ∂(f.pullback h •ₗ ν)) = ∫ₗ g ∂(f •ₗ μ) := by
  rw [layerIntegral_density, ← pullback_mul, layerIntegral_pullback μ ν h hm,
    layerIntegral_density]

/-- After reweighting, the map preserves the valuation on every open. -/
theorem layerValuation_pullback {Y : Type*} [SigmaFrame Y] (ν : SigmaValuation Y)
    (h : X →σ Y) (hm : ∀ U, ν (h U) = μ U) (f : 𝓛₊ X) (U : X) :
    (f.pullback h •ₗ ν) (h U) = (f •ₗ μ) U := by
  simpa only [pullback_indicator, layerIntegral_indicator] using
    layerIntegral_density_pullback μ ν h hm f (indicator U)

end LocaleLean.Integration
