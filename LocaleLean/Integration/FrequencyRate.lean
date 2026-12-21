/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/

module

public import LocaleLean.Integration.CoinFrequency
import all LocaleLean.Integration.CoinFrequency
public import Mathlib.Probability.Moments.Variance
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-! # A bias-independent schedule of estimates for testing model membership -/

open ProbabilityTheory MeasureTheory Filter
open scoped ENNReal Topology
namespace CantorSpace.Frequency
noncomputable section

variable (m : Measure Bool) [IsProbabilityMeasure m]

/-- Chebyshev's inequality with a deliberately loose bound on bit variance. -/
public theorem frequency_error {n : ℕ} (hn : 0 < n) {ε : ℝ} (he : 0 < ε) :
    streams m {x | ε ≤ |frequency n x - bias m|} ≤
      ENNReal.ofReal (1 / (n * ε^2 : ℝ)) := by
  let X (i : ℕ) (x : ℕ → Bool) := bit (x i)
  let μ := streams m
  have mb : Measurable bit := measurable_of_countable _
  have lp (i : ℕ) : MemLp (X i) 2 μ := by
    refine MemLp.of_bound (mb.comp (measurable_pi_apply i)).aestronglyMeasurable 1 ?_
    exact Eventually.of_forall fun x => by unfold X; cases x i <;> simp [bit]
  have mean (i : ℕ) : (∫ x, X i x ∂μ) = bias m := by
    have ev := measurePreserving_eval_infinitePi (fun _ : ℕ => m) i
    have eq := integral_map (μ := μ) ev.measurable.aemeasurable mb.aestronglyMeasurable
    rw [ev.map_eq] at eq
    exact eq.symm.trans (integral_indicator_one (measurableSet_singleton true))
  have bound (i : ℕ) : variance (X i) μ ≤ 1 := by
    apply (variance_le_expectation_sq (lp i).aestronglyMeasurable).trans
    have h : (X i)^2 ≤ᵐ[μ] fun _ => (1 : ℝ) :=
      Eventually.of_forall fun x => by simp only [Pi.pow_apply, X]; cases x i <;> simp [bit]
    exact (integral_mono_of_nonneg (Eventually.of_forall fun x => sq_nonneg (X i x))
      (integrable_const _) h).trans_eq (by simp)
  have indep : iIndepFun X μ :=
    iIndepFun_infinitePi (P := fun _ : ℕ => m) (X := fun _ => bit) (fun _ => mb)
  let Y := ∑ i ∈ Finset.range n, X i
  have ylp : MemLp Y 2 μ := by
    simpa only [Y, ← Finset.sum_apply] using memLp_finsetSum (Finset.range n) (fun i _ => lp i)
  have ey : (∫ x, Y x ∂μ) = n * bias m := by
    simp only [Y, Finset.sum_apply]
    rw [integral_finsetSum _ (fun i _ => (lp i).integrable (by norm_num))]
    simp [mean]
  have vy : variance Y μ ≤ n := by
    rw [IndepFun.variance_sum (s := Finset.range n)
      (fun i _ => lp i) (fun i _ j _ h => indep.indepFun h)]
    simpa using Finset.sum_le_sum (s := Finset.range n) fun i _ => bound i
  have pos : (0 : ℝ) < n := by positivity
  have cheb := meas_ge_le_variance_div_sq ylp (mul_pos he pos)
  rw [ey] at cheb
  refine le_trans (measure_mono ?_) (cheb.trans (ENNReal.ofReal_le_ofReal ?_))
  · intro x hx
    change ε ≤ |frequency n x - bias m| at hx
    change ε * n ≤ |Y x - n * bias m|
    have eq : Y x - n * bias m = (frequency n x - bias m) * n := by
      simp only [Y, Finset.sum_apply, X, frequency, sub_mul,
        div_mul_cancel₀ _ pos.ne', mul_comm (bias m)]
    rw [eq, abs_mul, abs_of_pos pos]
    exact mul_le_mul_of_nonneg_right hx pos.le
  · refine (div_le_div_of_nonneg_right vy (sq_nonneg _)).trans_eq ?_
    field_simp

public def samples (k : ℕ) := 2^k * (k+1)^2

/-- The same deterministic sample sizes work under every coin law. -/
public theorem scheduled_accuracy :
    ∀ᵐ x ∂streams m, ∀ᶠ k in atTop,
      |frequency (samples k) x - bias m| < 1 / (k + 1 : ℝ) := by
  let E (k : ℕ) := {x | 1 / (k + 1 : ℝ) ≤ |frequency (samples k) x - bias m|}
  have cost (k : ℕ) : streams m (E k) ≤ (2⁻¹ : ℝ≥0∞)^k := by
    have h := frequency_error m (n := samples k) (by unfold samples; positivity)
      (ε := 1 / (k + 1 : ℝ)) (by positivity)
    have e : 1 / ((samples k : ℝ) * (1 / (k + 1 : ℝ))^2) = (2⁻¹ : ℝ)^k := by
      unfold samples
      push_cast
      rw [inv_pow]
      field_simp
    rw [e, ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_inv_of_pos (by norm_num)] at h
    simpa [E] using h
  have fin : ∑' k, streams m (E k) ≠ ⊤ :=
    ne_of_lt ((tsum_le_tsum (f := fun k => streams m (E k)) (g := fun k => (2⁻¹ : ℝ≥0∞)^k)
      cost).trans_lt (by rw [ENNReal.tsum_geometric_two]; norm_num))
  filter_upwards [ae_eventually_notMem fin] with x hx
  exact hx.mono fun _ hn => lt_of_not_ge hn

end
end CantorSpace.Frequency
