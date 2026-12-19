/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.RandomCantor
import LocaleLean.Integration.CantorExpectation
import LocaleLean.Integration.UniformLower

/-! # Continuous Cantor expectations on the random quotient

Every continuous Cantor function transports to a uniformly simple-approximable
function on the random quotient. Its intrinsic uniform integral equals its
source continuous expectation. For nonnegative functions this also computes the
quotient lower integral, without lifting arbitrary quotient functions.
-/
namespace CantorSpace
open Reals TopologicalSpace LocaleLean.Integration Filter
open scoped Topology ENNReal

/-- Spatial uniform approximation implies analytic uniform approximation. -/
theorem UniformlyApproximates.analytic {F : C (Opens (ℕ → Bool))}
    {s : ℕ → C (Opens (ℕ → Bool))} (h : UniformlyApproximates F s) :
    LocaleLean.Integration.UniformlyApproximates F s := by
  intro r hr
  obtain ⟨N, hN⟩ := h (r : ℝ) (by exact_mod_cast hr)
  refine ⟨N, fun n hn => ?_⟩
  apply (C.anLE'_iff_evaluate_le _ _).mpr
  intro x
  simpa only [C.evaluate_abs, C.evaluate_sub, C.evaluate_ofReal] using (hN n hn x).le

/-- Every continuous pointfree Cantor function belongs to the uniform integral's domain. -/
theorem continuous_uniformSimple (F : C (Opens (ℕ → Bool))) : UniformSimple F :=
  ⟨expectationApprox F, expectationApprox_simple F, (expectationApprox_uniform F).analytic⟩

/-- The intrinsic uniform integral agrees with the existing continuous expectation. -/
theorem uniformIntegral_eq_continuousExpectation (F : C (Opens (ℕ → Bool))) :
    uniformIntegral cantorValuation F (continuous_uniformSimple F) = continuousExpectation F :=
  tendsto_nhds_unique
    (tendsto_uniformIntegral cantorValuation (continuous_uniformSimple F)
      (expectationApprox_simple F) (expectationApprox_uniform F).analytic)
    (tendsto_expectationApprox F)

/-- Integrate the transported function intrinsically on the random quotient. -/
noncomputable def randomContinuousExpectation (F : C (Opens (ℕ → Bool))) : ℝ :=
  uniformIntegral randomValuation (C.pullback randomMap F)
    ((continuous_uniformSimple F).pullback randomMap)

/-- Continuous Cantor expectation is preserved on the random quotient. -/
theorem randomContinuousExpectation_eq (F : C (Opens (ℕ → Bool))) :
    randomContinuousExpectation F = continuousExpectation F := by
  unfold randomContinuousExpectation
  rw [uniformIntegral_pullback cantorValuation randomValuation randomMap (fun _ => rfl)
      (continuous_uniformSimple F),
    uniformIntegral_eq_continuousExpectation]

/-- The quotient lower integral recovers the original nonnegative continuous
expectation, even when quotient clopens have no clopen lift. -/
theorem random_lowerIntegral_eq_continuousExpectation {F : C (Opens (ℕ → Bool))}
    (hF : C.AnLE' 0 F) :
    lowerIntegral randomValuation (C.pullback randomMap F) =
      ENNReal.ofReal (continuousExpectation F) := by
  rw [lowerIntegral_pullback_of_uniformSimple cantorValuation randomValuation randomMap
      (fun _ => rfl) (continuous_uniformSimple F) hF,
    lowerIntegral_eq_ofReal_uniformIntegral cantorValuation (continuous_uniformSimple F) hF,
    uniformIntegral_eq_continuousExpectation]

/-- Equality of quotient functions suffices: the chosen source representative is irrelevant. -/
theorem randomContinuousExpectation_congr {F G : C (Opens (ℕ → Bool))}
    (h : C.pullback randomMap F = C.pullback randomMap G) :
    randomContinuousExpectation F = randomContinuousExpectation G := by
  unfold randomContinuousExpectation
  congr 1

/-- Any simple approximation on the quotient, whether lifted or not, has this integral limit. -/
theorem tendsto_quotient_simpleIntegrals (F : C (Opens (ℕ → Bool)))
    {s : ℕ → C RandomOpens} (hs : ∀ n, IsSimple (s n))
    (h : LocaleLean.Integration.UniformlyApproximates (C.pullback randomMap F) s) :
    Tendsto (fun n => signedSimpleIntegral randomValuation (s n) (hs n).integrable)
      atTop (𝓝 (continuousExpectation F)) := by
  rw [← randomContinuousExpectation_eq]
  exact tendsto_uniformIntegral randomValuation
    ((continuous_uniformSimple F).pullback randomMap) hs h

/-- The extended quotient expectation agrees with its simple predecessor. -/
theorem randomContinuousExpectation_eq_simple {F : C (Opens (ℕ → Bool))}
    (hF : IsSimple F) : randomContinuousExpectation F = randomExpectation F hF := by
  rw [randomContinuousExpectation_eq, continuousExpectation_eq_simple hF, randomExpectation_eq]

@[simp] theorem randomContinuousExpectation_ofReal (r : ℝ) :
    randomContinuousExpectation (C.ofReal r) = r := by
  rw [randomContinuousExpectation_eq, continuousExpectation_ofReal]

theorem randomContinuousExpectation_add (F G : C (Opens (ℕ → Bool))) :
    randomContinuousExpectation (F + G) =
      randomContinuousExpectation F + randomContinuousExpectation G := by
  simp only [randomContinuousExpectation_eq, continuousExpectation_add]

theorem randomContinuousExpectation_smul (r : ℝ) (F : C (Opens (ℕ → Bool))) :
    randomContinuousExpectation (r • F) = r * randomContinuousExpectation F := by
  simp only [randomContinuousExpectation_eq, continuousExpectation_smul]

/-- A finite prefix table gives a certified approximation to the quotient expectation. -/
theorem randomContinuousExpectation_prefixPayoff_error (F : C (Opens (ℕ → Bool)))
    (n : ℕ) (q : (Fin n → Bool) → ℚ) {r : ℝ}
    (h : C.AnLE' (C.abs (F - prefixPayoff n q)) (C.ofReal r)) :
    |randomContinuousExpectation F - (1 / 2 : ℝ) ^ n * ∑ w : Fin n → Bool, (q w : ℝ)| ≤ r := by
  rw [randomContinuousExpectation_eq]
  exact continuousExpectation_prefixPayoff_error F n q h

end CantorSpace
