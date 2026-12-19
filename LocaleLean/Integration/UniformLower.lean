/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.Uniform
import LocaleLean.Integration.Lower

/-! # Uniform integration agrees with the nonnegative lower integral -/
universe u
namespace LocaleLean.Integration
open Reals SigmaValuation Filter
open scoped Topology ENNReal
variable {X Y : Type u} [SigmaFrame X] [SigmaFrame Y]

/-- An absolute error bound gives upper and lower shifted bounds. -/
theorem uniform_error_bounds {F s : C X} {r : ℚ}
    (h : C.AnLE' (C.abs (s - F)) (C.ofReal (r : ℝ))) :
    C.AnLE' (s - C.ofReal (r : ℝ)) F ∧ C.AnLE' F (s + C.ofReal (r : ℝ)) := by
  constructor
  · have hh := ((C.AnLE'_self_abs (s - F)).trans h).add_right (F - C.ofReal (r : ℝ))
    change C.AnLE' ((s - F) + (F - C.ofReal (r : ℝ)))
      (C.ofReal (r : ℝ) + (F - C.ofReal (r : ℝ))) at hh
    convert hh using 1 <;> ring
  · have hh := ((C.AnLE'_neg_abs (s - F)).trans h).add_right s
    change C.AnLE' (-(s - F) + s) (C.ofReal (r : ℝ) + s) at hh
    convert hh using 1 <;> ring

private theorem integral_ofRat (μ : SigmaValuation X) [IsProbabilityValuation μ]
    {r : ℚ} (hr : 0 ≤ r) :
    signedSimpleIntegral μ (C.ofReal (r : ℝ)) (IsSimple.ofRat r).integrable = (r : ℝ) := by
  rw [signedSimpleIntegral_eq_nonneg μ _ (IsNonnegSimple.ofRat hr),
    simpleIntegral_ofRat μ hr, IsProbabilityValuation.measure_top, mul_one,
    ENNReal.toReal_ofReal (show (0 : ℝ) ≤ (r : ℝ) by exact_mod_cast hr)]

/-- A uniform simple approximation supplies a finite nonnegative majorant. -/
theorem lowerIntegral_ne_top_of_uniformSimple (μ : SigmaValuation X)
    [IsProbabilityValuation μ] {F : C X} (hF : UniformSimple F) (h0 : C.AnLE' 0 F) :
    lowerIntegral μ F ≠ ⊤ := by
  obtain ⟨s, hs, hS⟩ := hF
  obtain ⟨N, hN⟩ := hS 1 (by norm_num)
  have hu := (uniform_error_bounds (hN N le_rfl)).2
  have hp : IsNonnegSimple (s N + C.ofReal (1 : ℝ)) :=
    (isNonnegSimple_iff _).mpr ⟨(hs N).add (IsSimple.ofRat 1), h0.trans hu⟩
  exact ne_top_of_le_ne_top ((hp.integrable_iff μ).mp hp.isSimple.integrable)
    (lowerIntegral_le_simpleIntegral μ hp hu)

/-- The lower integral lies within the uniform error of any simple approximation.
The lower comparison clips the shifted simple at zero; the upper comparison
bounds every admissible minorant by a single nonnegative simple majorant. -/
theorem lowerIntegral_error_le (μ : SigmaValuation X) [IsProbabilityValuation μ]
    {F s : C X} (h0 : C.AnLE' 0 F) (hs : IsSimple s) {r : ℚ} (hr : 0 ≤ r)
    (h : C.AnLE' (C.abs (s - F)) (C.ofReal (r : ℝ)))
    (hfin : lowerIntegral μ F ≠ ⊤) :
    |signedSimpleIntegral μ s hs.integrable - (lowerIntegral μ F).toReal| ≤ (r : ℝ) := by
  obtain ⟨hl, hu⟩ := uniform_error_bounds h
  have hsu := hs.add (IsSimple.ofRat r)
  have hnu : IsNonnegSimple (s + C.ofReal (r : ℝ)) :=
    (isNonnegSimple_iff _).mpr ⟨hsu, h0.trans hu⟩
  have hup := ENNReal.toReal_mono ((hnu.integrable_iff μ).mp hsu.integrable)
    (lowerIntegral_le_simpleIntegral μ hnu hu)
  rw [← signedSimpleIntegral_eq_nonneg μ hsu.integrable hnu,
    signedSimpleIntegral_add μ hs.integrable (IsSimple.ofRat r).integrable,
    integral_ofRat μ hr] at hup
  have hsl := hs.sub (IsSimple.ofRat r)
  have hnl := hsl.isNonnegSimple_posPart
  have hlf : C.AnLE' (C.posPart (s - C.ofReal (r : ℝ))) F :=
    C.AnLE'.max_le hl h0
  have hlo := ENNReal.toReal_mono hfin (simpleIntegral_le_lowerIntegral μ hnl hlf)
  rw [← signedSimpleIntegral_eq_nonneg μ hnl.isSimple.integrable hnl] at hlo
  have hm := signedSimpleIntegral_mono μ hsl.integrable hnl.isSimple.integrable
    (C.AnLE'_self_posPart (s - C.ofReal (r : ℝ)))
  rw [signedSimpleIntegral_sub μ hs.integrable (IsSimple.ofRat r).integrable,
    integral_ofRat μ hr] at hm
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- The real-valued uniform integral is the finite lower integral viewed in ℝ. -/
theorem uniformIntegral_eq_lowerIntegral_toReal (μ : SigmaValuation X)
    [IsProbabilityValuation μ] {F : C X} (hF : UniformSimple F) (h0 : C.AnLE' 0 F) :
    uniformIntegral μ F hF = (lowerIntegral μ F).toReal := by
  have hfin := lowerIntegral_ne_top_of_uniformSimple μ hF h0
  obtain ⟨s, hs, hS⟩ := hF
  have hFX : UniformSimple F := ⟨s, hs, hS⟩
  apply tendsto_nhds_unique (tendsto_uniformIntegral μ hFX hs hS)
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨r, hr, hrε⟩ := exists_rat_btwn hε
  have hrQ : (0 : ℚ) < r := by exact_mod_cast hr
  obtain ⟨N, hN⟩ := hS r hrQ
  refine ⟨N, fun n hn => ?_⟩
  rw [Real.dist_eq]
  exact (lowerIntegral_error_le μ h0 (hs n) hrQ.le (hN n hn) hfin).trans_lt hrε

/-- Uniform integration agrees with the lower integral on the common nonnegative domain. -/
theorem lowerIntegral_eq_ofReal_uniformIntegral (μ : SigmaValuation X)
    [IsProbabilityValuation μ] {F : C X} (hF : UniformSimple F) (h0 : C.AnLE' 0 F) :
    lowerIntegral μ F = ENNReal.ofReal (uniformIntegral μ F hF) := by
  rw [uniformIntegral_eq_lowerIntegral_toReal μ hF h0,
    ENNReal.ofReal_toReal (lowerIntegral_ne_top_of_uniformSimple μ hF h0)]

/-- The uniform integral is nonnegative on nonnegative functions. -/
theorem uniformIntegral_nonneg (μ : SigmaValuation X) [IsProbabilityValuation μ]
    {F : C X} (hF : UniformSimple F) (h0 : C.AnLE' 0 F) : 0 ≤ uniformIntegral μ F hF := by
  rw [uniformIntegral_eq_lowerIntegral_toReal μ hF h0]
  exact ENNReal.toReal_nonneg

/-- The target may have more simple functions. Uniform approximation on the
source still suffices for equality of the two suprema of minorants. -/
theorem lowerIntegral_pullback_of_uniformSimple (μ : SigmaValuation X) (ν : SigmaValuation Y)
    [IsProbabilityValuation μ] [IsProbabilityValuation ν]
    (h : X →σ Y) (hm : ∀ a, ν (h a) = μ a) {F : C X}
    (hF : UniformSimple F) (h0 : C.AnLE' 0 F) :
    lowerIntegral ν (C.pullback h F) = lowerIntegral μ F := by
  have hp : C.AnLE' (C.pullback h 0) (C.pullback h F) :=
    ⟨C.pullback_anMono h h0.1, fun q => SigmaFrameHomClass.monotone h (h0.2 q)⟩
  rw [C.zero_def, C.pullback_ofReal, ← C.zero_def] at hp
  rw [lowerIntegral_eq_ofReal_uniformIntegral ν (hF.pullback h) hp,
    uniformIntegral_pullback μ ν h hm hF, lowerIntegral_eq_ofReal_uniformIntegral μ hF h0]

end LocaleLean.Integration
