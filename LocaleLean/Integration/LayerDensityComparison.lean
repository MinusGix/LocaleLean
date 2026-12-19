/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.LayerDensity
import LocaleLean.Integration.LayerComparison
import LocaleLean.Integration.LayerSpatial
import LocaleLean.LowerReals.MulComparison
import Mathlib.MeasureTheory.Measure.WithDensity

/-! # Density comparison with clopen simple integration and Borel measures -/

namespace LocaleLean.Integration
open MeasureTheory TopologicalSpace
open scoped LocaleIntegral ENNReal

/-- On clopen rational simples the two ways to weight the valuation agree. -/
theorem layerValuation_ofSimple {X : Type*} [SigmaFrame X] (μ : SigmaValuation X)
    {f : Reals.C X} (hf : IsNonnegSimple f) :
    (NonnegFunction.ofSimple hf).toLower •ₗ μ = simpleIntegralValuation μ f hf := by
  ext U
  exact layerIntegral_ofSimple (μ.restrict U) hf

variable {α : Type*} [TopologicalSpace α] [MeasurableSpace α] [BorelSpace α]

/-- Restricting a Borel measure to opens commutes with weighting by a lower function. -/
theorem layerValuation_ofMeasure (ν : Measure α) (f : 𝓛₊ (Opens α)) :
    f •ₗ SigmaValuation.ofMeasure ν = SigmaValuation.ofMeasure (ν.withDensity f.evaluate) := by
  ext U
  have hr : (SigmaValuation.ofMeasure ν).restrict U = SigmaValuation.ofMeasure (ν.restrict U) := by
    ext V
    change ν ((U ⊓ V : Opens α) : Set α) = ν.restrict U V
    rw [Measure.restrict_apply V.isOpen.measurableSet]
    simp only [Opens.coe_inf, Set.inter_comm]
  rw [layerValuation_apply, hr, layerIntegral_eq_lintegral]
  exact (withDensity_apply _ U.isOpen.measurableSet).symm

/-- Reading the pointfree density formula as a classical integral of a product. -/
theorem layerIntegral_density_eq_lintegral (ν : Measure α) (f g : 𝓛₊ (Opens α)) :
    (∫ₗ g ∂(f •ₗ SigmaValuation.ofMeasure ν)) = ∫⁻ x, f.evaluate x * g.evaluate x ∂ν := by
  rw [layerIntegral_density, layerIntegral_eq_lintegral]
  simp only [LowerFunction.evaluate_mul]

end LocaleLean.Integration
