/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.CantorExpectation
import LocaleLean.Integration.Lower
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Classical comparison on Cantor space with finite Borel measures -/
namespace CantorSpace
open Reals TopologicalSpace LocaleLean.Integration MeasureTheory Filter
open scoped ENNReal Topology

instance finiteValuation_ofMeasure (ν : Measure (ℕ → Bool)) [IsFiniteMeasure ν] :
    SigmaValuation.IsFiniteValuation (SigmaValuation.ofMeasure ν) where
  measure_top_lt_top := measure_ne_top ν _

theorem integrable_evaluate (ν : Measure (ℕ → Bool)) [IsFiniteMeasure ν]
    (F : C (Opens (ℕ → Bool))) : Integrable (C.evaluate F) ν :=
  (C.continuous_evaluate F).integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact

/-- Ordinary integral of an indicator is its clopen's measure. -/
theorem integral_evaluate_char (ν : Measure (ℕ → Bool)) [IsFiniteMeasure ν]
    (S : Clopen (Opens (ℕ → Bool))) :
    ∫ x, C.evaluate S.χ x ∂ν = (ν (S.elt : Set (ℕ → Bool))).toReal := by
  classical
  have he : C.evaluate S.χ = (S.elt : Set (ℕ → Bool)).indicator (fun _ => (1 : ℝ)) := by
    funext x
    simp only [Clopen.evaluate_char, Set.indicator_apply]
    rfl
  rw [he, integral_indicator S.elt.isOpen.measurableSet]
  simp only [integral_const, smul_eq_mul, mul_one]
  change (ν.restrict (S.elt : Set (ℕ → Bool)) Set.univ).toReal = _
  rw [Measure.restrict_apply_univ]

private theorem integral_evaluate_rep (ν : Measure (ℕ → Bool)) [IsFiniteMeasure ν]
    (s : SimpleRep (Opens (ℕ → Bool))) :
    ∫ x, C.evaluate s.eval x ∂ν = s.signedSum (SigmaValuation.ofMeasure ν) := by
  induction s with
  | nil => simp [SimpleRep.signedSum]
  | cons a s ih =>
    rcases a with ⟨q, S⟩
    simp only [SimpleRep.eval_cons, C.evaluate_add]
    rw [integral_add (integrable_evaluate ν _) (integrable_evaluate ν _)]
    simp only [C.evaluate_smul, integral_const_mul, integral_evaluate_char, ih,
      SimpleRep.signedSum, List.map_cons, List.sum_cons]
    rfl

/-- The original signed simple integral agrees with the ordinary integral. -/
theorem signedSimpleIntegral_eq_integral (ν : Measure (ℕ → Bool)) [IsFiniteMeasure ν]
    {F : C (Opens (ℕ → Bool))} (hF : IsSimple F) :
    signedSimpleIntegral (SigmaValuation.ofMeasure ν) F hF.integrable =
      ∫ x, C.evaluate F x ∂ν := by
  obtain ⟨s, hs, he⟩ := hF.exists_partition
  rw [signedSimpleIntegral_eq_sum _ _ hs.1 he, ← integral_evaluate_rep, he]

/-- Comparison for nonnegative simples, retaining the extended-nonnegative value. -/
theorem simpleIntegral_eq_ofReal_integral (ν : Measure (ℕ → Bool)) [IsFiniteMeasure ν]
    {F : C (Opens (ℕ → Bool))} (hF : IsNonnegSimple F) :
    simpleIntegral (SigmaValuation.ofMeasure ν) F hF =
      ENNReal.ofReal (∫ x, C.evaluate F x ∂ν) := by
  have h := signedSimpleIntegral_eq_integral ν hF.isSimple
  rw [signedSimpleIntegral_eq_nonneg _ _ hF] at h
  rw [← h, ENNReal.ofReal_toReal ((hF.integrable_iff _).mp hF.isSimple.integrable)]

/-- Shift a close table downward and truncate at zero to obtain a simple minorant. -/
theorem exists_nonnegSimple_minorant (F : C (Opens (ℕ → Bool))) (hF : C.AnLE' 0 F)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (S : C (Opens (ℕ → Bool))) (_hS : IsNonnegSimple S),
      C.AnLE' S F ∧ ∀ x, |C.evaluate S x - C.evaluate F x| < ε := by
  obtain ⟨r, hr, hrε⟩ := exists_rat_btwn (half_pos hε)
  obtain ⟨n, q, hq⟩ := exists_rational_prefix_approximation
    (C.evaluate F) (C.continuous_evaluate F) hr
  let P := prefixPayoff n q
  let S := C.posPart (P - C.ofReal (r : ℝ))
  have hS : IsNonnegSimple S :=
    ((prefixPayoff_isSimple n q).sub (IsSimple.ofRat r)).isNonnegSimple_posPart
  have hb (x : ℕ → Bool) : C.evaluate S x ≤ C.evaluate F x := by
    have hx := abs_lt.mp (hq x)
    have hn := (C.anLE'_iff_evaluate_le _ _).mp hF x
    simp only [C.evaluate_zero] at hn
    change C.evaluate (C.posPart (P - C.ofReal (r : ℝ))) x ≤ _
    rw [C.evaluate_posPart, C.evaluate_sub, C.evaluate_ofReal, evaluate_prefixPayoff]
    exact max_le (by linarith) hn
  refine ⟨S, hS, (C.anLE'_iff_evaluate_le _ _).mpr hb, fun x => ?_⟩
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hb x))]
  have hx := abs_lt.mp (hq x)
  have hl : C.evaluate P x - (r : ℝ) ≤ C.evaluate S x := by
    change _ ≤ C.evaluate (C.posPart _) x
    rw [C.evaluate_posPart, C.evaluate_sub, C.evaluate_ofReal]
    exact le_max_left _ _
  rw [evaluate_prefixPayoff] at hl
  linarith

/-- Continuous nonnegative Cantor functions admit uniformly converging nonnegative minorants. -/
theorem exists_uniform_nonneg_minorants (F : C (Opens (ℕ → Bool))) (hF : C.AnLE' 0 F) :
    ∃ s : ℕ → C (Opens (ℕ → Bool)), (∀ n, IsNonnegSimple (s n)) ∧
      (∀ n, C.AnLE' (s n) F) ∧ UniformlyApproximates F s := by
  have ha := fun n : ℕ => exists_nonnegSimple_minorant F hF
    (ε := 1 / ((n : ℝ) + 1)) (by positivity)
  choose s hs hle he using ha
  refine ⟨s, hs, hle, fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (gt_mem_nhds hε))
  exact ⟨N, fun n hn x => (he n x).trans (hN n hn)⟩

theorem UniformlyApproximates.tendsto_evaluate {F : C (Opens (ℕ → Bool))}
    {s : ℕ → C (Opens (ℕ → Bool))} (h : UniformlyApproximates F s) (x : ℕ → Bool) :
    Tendsto (fun n => C.evaluate (s n) x) atTop (𝓝 (C.evaluate F x)) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨N, hN⟩ := h ε hε
  exact ⟨N, fun n hn => by simpa only [Real.dist_eq] using hN n hn x⟩

private theorem tendsto_integral_minorants (ν : Measure (ℕ → Bool)) [IsFiniteMeasure ν]
    {F : C (Opens (ℕ → Bool))} {s : ℕ → C (Opens (ℕ → Bool))}
    (hs : ∀ n, IsNonnegSimple (s n)) (hle : ∀ n, C.AnLE' (s n) F)
    (hu : UniformlyApproximates F s) :
    Tendsto (fun n => ∫ x, C.evaluate (s n) x ∂ν) atTop (𝓝 (∫ x, C.evaluate F x ∂ν)) := by
  apply tendsto_integral_of_dominated_convergence (C.evaluate F)
    (fun n => (integrable_evaluate ν (s n)).aestronglyMeasurable) (integrable_evaluate ν F)
  · intro n
    apply ae_of_all
    intro x
    have hn := (C.anLE'_iff_evaluate_le _ _).mp ((isNonnegSimple_iff _).mp (hs n)).2 x
    simp only [C.evaluate_zero] at hn
    rw [Real.norm_eq_abs, abs_of_nonneg hn]
    exact (C.anLE'_iff_evaluate_le _ _).mp (hle n) x
  · exact ae_of_all _ hu.tendsto_evaluate

/-- On nonnegative continuous Cantor functions the lower integral is the ordinary integral. -/
theorem lowerIntegral_eq_ofReal_integral (ν : Measure (ℕ → Bool)) [IsFiniteMeasure ν]
    {F : C (Opens (ℕ → Bool))} (hF : C.AnLE' 0 F) :
    lowerIntegral (SigmaValuation.ofMeasure ν) F = ENNReal.ofReal (∫ x, C.evaluate F x ∂ν) := by
  apply le_antisymm
  · apply lowerIntegral_le
    intro S hS hSF
    rw [simpleIntegral_eq_ofReal_integral ν hS]
    apply ENNReal.ofReal_le_ofReal
    exact integral_mono (integrable_evaluate ν S) (integrable_evaluate ν F)
      ((C.anLE'_iff_evaluate_le _ _).mp hSF)
  · obtain ⟨s, hs, hle, hu⟩ := exists_uniform_nonneg_minorants F hF
    apply le_of_tendsto' (ENNReal.tendsto_ofReal (tendsto_integral_minorants ν hs hle hu))
    intro n
    rw [← simpleIntegral_eq_ofReal_integral ν (hs n)]
    exact simpleIntegral_le_lowerIntegral _ (hs n) (hle n)

private theorem continuousExpectation_eq_integral_nonneg {F : C (Opens (ℕ → Bool))}
    (hF : C.AnLE' 0 F) : continuousExpectation F = ∫ x, C.evaluate F x ∂cantorMeasure := by
  obtain ⟨s, hs, hle, hu⟩ := exists_uniform_nonneg_minorants F hF
  have ht := tendsto_expectation_of_uniform (fun n => (hs n).isSimple) hu
  have he n : expectation (s n) (hs n).isSimple = ∫ x, C.evaluate (s n) x ∂cantorMeasure :=
    signedSimpleIntegral_eq_integral cantorMeasure (hs n).isSimple
  simp only [he] at ht
  exact tendsto_nhds_unique ht (tendsto_integral_minorants cantorMeasure hs hle hu)

/-- The approximation-defined expectation agrees with the classical fair-coin integral. -/
theorem continuousExpectation_eq_integral (F : C (Opens (ℕ → Bool))) :
    continuousExpectation F = ∫ x, C.evaluate F x ∂cantorMeasure := by
  have he : F = C.posPart F - C.posPart (-F) := by
    apply C.evaluate_ext
    intro x
    simp only [C.evaluate_sub, C.evaluate_posPart, C.evaluate_neg]
    by_cases hx : 0 ≤ C.evaluate F x
    · rw [max_eq_left hx, max_eq_right (neg_nonpos.mpr hx), sub_zero]
    · have hx := le_of_not_ge hx
      rw [max_eq_right hx, max_eq_left (neg_nonneg.mpr hx)]
      ring
  rw [he, continuousExpectation_sub,
    continuousExpectation_eq_integral_nonneg (C.AnLE'_zero_posPart _),
    continuousExpectation_eq_integral_nonneg (C.AnLE'_zero_posPart _)]
  simp only [C.evaluate_sub]
  rw [integral_sub (integrable_evaluate _ _) (integrable_evaluate _ _)]

/-- The lower integral and approximation-defined expectation coincide on nonnegative functions. -/
theorem lowerIntegral_eq_continuousExpectation {F : C (Opens (ℕ → Bool))}
    (hF : C.AnLE' 0 F) :
    lowerIntegral cantorValuation F = ENNReal.ofReal (continuousExpectation F) := by
  rw [continuousExpectation_eq_integral]
  exact lowerIntegral_eq_ofReal_integral cantorMeasure hF

/-- Lebesgue comparison makes the precise spatial convergence route available. -/
theorem lowerIntegral_eq_lintegral (ν : Measure (ℕ → Bool)) [IsFiniteMeasure ν]
    {F : C (Opens (ℕ → Bool))} (hF : C.AnLE' 0 F) :
    lowerIntegral (SigmaValuation.ofMeasure ν) F = ∫⁻ x, ENNReal.ofReal (C.evaluate F x) ∂ν := by
  rw [lowerIntegral_eq_ofReal_integral ν hF]
  apply ofReal_integral_eq_lintegral_ofReal (integrable_evaluate ν F)
  apply ae_of_all
  intro x
  change 0 ≤ C.evaluate F x
  simpa only [C.evaluate_zero] using (C.anLE'_iff_evaluate_le _ _).mp hF x

end CantorSpace
