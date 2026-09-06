/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.CantorComparison
import Mathlib.MeasureTheory.Measure.WithDensity

/-! # Spatial convergence and integration on Cantor opens

These results concern continuous real-valued functions on Cantor space, represented
pointfreely, and finite Borel measures. They transport mathlib's convergence theorems
through the proved comparison. Limits must be supplied in the continuous function
class; no arbitrary-locale limit construction is asserted.
-/
namespace CantorSpace
open Reals TopologicalSpace LocaleLean.Integration MeasureTheory Filter
open scoped ENNReal Topology
variable (ν : Measure (ℕ → Bool)) [IsFiniteMeasure ν]

/-- Monotone convergence for nonnegative continuous integrands and a continuous limit. -/
theorem lowerIntegral_tendsto_of_monotone
    (s : ℕ → C (Opens (ℕ → Bool))) (F : C (Opens (ℕ → Bool)))
    (hs : ∀ n, C.AnLE' 0 (s n)) (hF : C.AnLE' 0 F)
    (hm : ∀ᵐ x ∂ν, Monotone (fun n => C.evaluate (s n) x))
    (hl : ∀ᵐ x ∂ν, Tendsto (fun n => C.evaluate (s n) x) atTop (𝓝 (C.evaluate F x))) :
    Tendsto (fun n => lowerIntegral (SigmaValuation.ofMeasure ν) (s n)) atTop
      (𝓝 (lowerIntegral (SigmaValuation.ofMeasure ν) F)) := by
  simp only [lowerIntegral_eq_lintegral ν (hs _), lowerIntegral_eq_lintegral ν hF]
  apply lintegral_tendsto_of_tendsto_of_monotone
    (fun n =>
      (ENNReal.continuous_ofReal.comp (C.continuous_evaluate (s n))).measurable.aemeasurable)
  · exact hm.mono (fun x hx i j hij => ENNReal.ofReal_le_ofReal (hx hij))
  · exact hl.mono (fun x hx => ENNReal.tendsto_ofReal hx)

/-- Finite additivity for nonnegative continuous functions, without simplicity assumptions. -/
theorem lowerIntegral_add (F G : C (Opens (ℕ → Bool)))
    (hF : C.AnLE' 0 F) (hG : C.AnLE' 0 G) :
    lowerIntegral (SigmaValuation.ofMeasure ν) (F + G) =
      lowerIntegral (SigmaValuation.ofMeasure ν) F +
        lowerIntegral (SigmaValuation.ofMeasure ν) G := by
  have hFG : C.AnLE' 0 (F + G) := by
    have hh := hF.add hG
    change C.AnLE' (0 + 0) (F + G) at hh
    simpa only [add_zero] using hh
  rw [lowerIntegral_eq_ofReal_integral ν hFG,
    lowerIntegral_eq_ofReal_integral ν hF, lowerIntegral_eq_ofReal_integral ν hG]
  simp only [C.evaluate_add]
  rw [integral_add (integrable_evaluate ν F) (integrable_evaluate ν G)]
  apply ENNReal.ofReal_add
  · apply integral_nonneg
    intro x
    change 0 ≤ C.evaluate F x
    simpa only [C.evaluate_zero] using (C.anLE'_iff_evaluate_le _ _).mp hF x
  · apply integral_nonneg
    intro x
    change 0 ≤ C.evaluate G x
    simpa only [C.evaluate_zero] using (C.anLE'_iff_evaluate_le _ _).mp hG x

/-- The indefinite nonnegative integral as a valuation on opens. -/
noncomputable def integralValuation (F : C (Opens (ℕ → Bool))) :
    SigmaValuation (Opens (ℕ → Bool)) :=
  SigmaValuation.ofMeasure (ν.withDensity (fun x => ENNReal.ofReal (C.evaluate F x)))

omit [IsFiniteMeasure ν] in
/-- Restriction of the spatial valuation agrees with restriction of its measure. -/
theorem ofMeasure_restrict (U : Opens (ℕ → Bool)) :
    (SigmaValuation.ofMeasure ν).restrict U = SigmaValuation.ofMeasure (ν.restrict U) := by
  ext V
  change ν ((U ⊓ V : Opens (ℕ → Bool)) : Set (ℕ → Bool)) = ν.restrict U V
  rw [Measure.restrict_apply V.isOpen.measurableSet]
  simp only [Opens.coe_inf, Set.inter_comm]

/-- The density valuation evaluates to the restricted lower integral on every open. -/
theorem integralValuation_apply (F : C (Opens (ℕ → Bool))) (hF : C.AnLE' 0 F)
    (U : Opens (ℕ → Bool)) :
    integralValuation ν F U = lowerIntegral (SigmaValuation.ofMeasure (ν.restrict U)) F := by
  rw [lowerIntegral_eq_lintegral (ν.restrict U) hF]
  exact withDensity_apply _ U.isOpen.measurableSet

/-- The indefinite valuation also agrees with the existing valuation-restriction API. -/
theorem integralValuation_eq_restricted_lower (F : C (Opens (ℕ → Bool))) (hF : C.AnLE' 0 F)
    (U : Opens (ℕ → Bool)) :
    integralValuation ν F U = lowerIntegral ((SigmaValuation.ofMeasure ν).restrict U) F := by
  rw [ofMeasure_restrict ν U, integralValuation_apply ν F hF]

/-- Fatou's inequality for a continuous nonnegative minorant of the pointwise liminf. -/
theorem lowerIntegral_fatou (s : ℕ → C (Opens (ℕ → Bool)))
    (F : C (Opens (ℕ → Bool))) (hs : ∀ n, C.AnLE' 0 (s n)) (hF : C.AnLE' 0 F)
    (h : ∀ᵐ x ∂ν, ENNReal.ofReal (C.evaluate F x) ≤
      liminf (fun n => ENNReal.ofReal (C.evaluate (s n) x)) atTop) :
    lowerIntegral (SigmaValuation.ofMeasure ν) F ≤
      liminf (fun n => lowerIntegral (SigmaValuation.ofMeasure ν) (s n)) atTop := by
  simp only [lowerIntegral_eq_lintegral ν hF, lowerIntegral_eq_lintegral ν (hs _)]
  exact (lintegral_mono_ae h).trans (lintegral_liminf_le fun n =>
    (ENNReal.continuous_ofReal.comp (C.continuous_evaluate (s n))).measurable)

/-- Signed spatial integral for continuous Cantor functions; finiteness follows from compactness. -/
noncomputable def spatialIntegral (F : C (Opens (ℕ → Bool))) : ℝ :=
  ∫ x, C.evaluate F x ∂ν

theorem spatialIntegral_eq_signedSimpleIntegral {F : C (Opens (ℕ → Bool))} (hF : IsSimple F) :
    spatialIntegral ν F = signedSimpleIntegral (SigmaValuation.ofMeasure ν) F hF.integrable :=
  (signedSimpleIntegral_eq_integral ν hF).symm

/-- Signed dominated convergence, allowing an arbitrary integrable dominating function. -/
theorem spatialIntegral_dominated_convergence
    (s : ℕ → C (Opens (ℕ → Bool))) (F : C (Opens (ℕ → Bool))) (bound : (ℕ → Bool) → ℝ)
    (hb : Integrable bound ν)
    (hs : ∀ n, ∀ᵐ x ∂ν, |C.evaluate (s n) x| ≤ bound x)
    (hl : ∀ᵐ x ∂ν, Tendsto (fun n => C.evaluate (s n) x) atTop (𝓝 (C.evaluate F x))) :
    Tendsto (fun n => spatialIntegral ν (s n)) atTop (𝓝 (spatialIntegral ν F)) := by
  apply tendsto_integral_of_dominated_convergence bound
    (fun n => (integrable_evaluate ν (s n)).aestronglyMeasurable) hb
  · simpa only [Real.norm_eq_abs] using hs
  · exact hl

/-- Dominated convergence for the expectation originally defined by finite table averages. -/
theorem continuousExpectation_dominated_convergence
    (s : ℕ → C (Opens (ℕ → Bool))) (F : C (Opens (ℕ → Bool))) (bound : (ℕ → Bool) → ℝ)
    (hb : Integrable bound cantorMeasure)
    (hs : ∀ n, ∀ᵐ x ∂cantorMeasure, |C.evaluate (s n) x| ≤ bound x)
    (hl : ∀ᵐ x ∂cantorMeasure, Tendsto (fun n => C.evaluate (s n) x) atTop (𝓝 (C.evaluate F x))) :
    Tendsto (fun n => continuousExpectation (s n)) atTop (𝓝 (continuousExpectation F)) := by
  simp only [continuousExpectation_eq_integral]
  exact spatialIntegral_dominated_convergence cantorMeasure s F bound hb hs hl

/-- Monotone convergence also identifies the supremum of the integral values. -/
theorem lowerIntegral_eq_iSup_of_monotone
    (s : ℕ → C (Opens (ℕ → Bool))) (F : C (Opens (ℕ → Bool)))
    (hs : ∀ n, C.AnLE' 0 (s n)) (hF : C.AnLE' 0 F)
    (hm : ∀ᵐ x ∂ν, Monotone (fun n => C.evaluate (s n) x))
    (hl : ∀ᵐ x ∂ν, Tendsto (fun n => C.evaluate (s n) x) atTop (𝓝 (C.evaluate F x))) :
    lowerIntegral (SigmaValuation.ofMeasure ν) F =
      ⨆ n, lowerIntegral (SigmaValuation.ofMeasure ν) (s n) := by
  have hi : Monotone (fun n => lowerIntegral (SigmaValuation.ofMeasure ν) (s n)) := by
    intro i j hij
    change lowerIntegral (SigmaValuation.ofMeasure ν) (s i) ≤
      lowerIntegral (SigmaValuation.ofMeasure ν) (s j)
    rw [lowerIntegral_eq_lintegral ν (hs i), lowerIntegral_eq_lintegral ν (hs j)]
    exact lintegral_mono_ae (hm.mono fun x hx => ENNReal.ofReal_le_ofReal (hx hij))
  exact tendsto_nhds_unique (lowerIntegral_tendsto_of_monotone ν s F hs hF hm hl)
    (tendsto_atTop_iSup hi)

/-- Continuity from below when the open region increases and the integrand is fixed. -/
theorem lowerIntegralOn_iSup (F : C (Opens (ℕ → Bool))) (hF : C.AnLE' 0 F)
    (U : ℕ → Opens (ℕ → Bool)) (hU : Monotone U) :
    lowerIntegral (SigmaValuation.ofMeasure
      (ν.restrict ((⨆ n, U n : Opens (ℕ → Bool)) : Set (ℕ → Bool)))) F =
      ⨆ n, lowerIntegral (SigmaValuation.ofMeasure (ν.restrict (U n))) F := by
  have he : SigmaCompleteLattice.σSup U = ⨆ n, U n := by
    apply le_antisymm
    · exact SigmaCompleteLattice.σSup_le _ _ (fun n => le_iSup U n)
    · exact iSup_le (SigmaCompleteLattice.le_σSup U)
  simpa only [he, integralValuation_apply ν F hF] using (integralValuation ν F).σcontinuous hU

/-- Real linearity of the signed spatial integral. -/
noncomputable def spatialIntegralLinear : C (Opens (ℕ → Bool)) →ₗ[ℝ] ℝ where
  toFun := spatialIntegral ν
  map_add' F G := by
    simp only [spatialIntegral, C.evaluate_add]
    exact integral_add (integrable_evaluate ν F) (integrable_evaluate ν G)
  map_smul' r F := by
    simp only [spatialIntegral, C.evaluate_smul, integral_const_mul, smul_eq_mul, RingHom.id_apply]

theorem spatialIntegral_mono {F G : C (Opens (ℕ → Bool))} (h : C.AnLE' F G) :
    spatialIntegral ν F ≤ spatialIntegral ν G :=
  integral_mono (integrable_evaluate ν F) (integrable_evaluate ν G)
    ((C.anLE'_iff_evaluate_le _ _).mp h)

/-- The signed extension is the difference of the lower integrals of its two nonnegative parts. -/
theorem spatialIntegral_eq_lower_parts (F : C (Opens (ℕ → Bool))) :
    spatialIntegral ν F =
      (lowerIntegral (SigmaValuation.ofMeasure ν) (C.posPart F)).toReal -
      (lowerIntegral (SigmaValuation.ofMeasure ν) (C.posPart (-F))).toReal := by
  have hp (G : C (Opens (ℕ → Bool))) :
      (lowerIntegral (SigmaValuation.ofMeasure ν) (C.posPart G)).toReal =
        ∫ x, C.evaluate (C.posPart G) x ∂ν := by
    rw [lowerIntegral_eq_ofReal_integral ν (C.AnLE'_zero_posPart G)]
    apply ENNReal.toReal_ofReal
    apply integral_nonneg
    intro x
    change 0 ≤ C.evaluate (C.posPart G) x
    rw [C.evaluate_posPart]
    exact le_max_right _ _
  rw [hp F, hp (-F), ← integral_sub (integrable_evaluate ν _) (integrable_evaluate ν _)]
  apply integral_congr_ae
  apply ae_of_all
  intro x
  simp only [C.evaluate_posPart, C.evaluate_neg]
  by_cases hx : 0 ≤ C.evaluate F x
  · rw [max_eq_left hx, max_eq_right (neg_nonpos.mpr hx), sub_zero]
  · have hx := le_of_not_ge hx
    rw [max_eq_right hx, max_eq_left (neg_nonneg.mpr hx)]
    ring

end CantorSpace
