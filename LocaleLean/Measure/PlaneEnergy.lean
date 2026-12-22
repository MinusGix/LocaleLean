/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Measure.Covariance
import LocaleLean.Measure.LogWeight

/-! # Logarithmic weights change little along random steps

Let `ξ` be a random vector in the plane with mean zero and finite second moment. In
coordinates in which its covariance is the identity, the average change of the logarithmic
weights along `ξ` tends to zero in mean (`plane_change`).

By Taylor's formula the average change is the Laplacian of the weight, which is small, and the
average of the error `gap`. The error of a step `v` has integral at most a multiple of
`|v| ^ 2`, and it tends to zero for each `v` (`lintegral_gap`, `lintegral_gap'`). So the
average tends to zero by dominated convergence.
-/

open MeasureTheory Filter Topology Set Module
open scoped ENNReal RealInnerProductSpace

namespace Energy
noncomputable section

/-! ### Four antiderivatives -/

theorem inv_tendsto (c : ℝ) : Tendsto (fun q : ℝ => 1 / (c + q)) atTop (𝓝 0) := by
  refine (tendsto_atTop_add_const_left atTop c tendsto_id).inv_tendsto_atTop.congr fun q => ?_
  simp

theorem log_tendsto : Tendsto (fun n : ℕ => 1 / Real.log ((n : ℝ) + 2)) atTop (𝓝 0) := by
  refine (Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_right atTop (2 : ℝ)
    tendsto_natCast_atTop_atTop)).inv_tendsto_atTop.congr fun n => ?_
  simp

theorem weight_vanishes {S : ℝ} (hS : 1 < S) : Tendsto (weight S) atTop (𝓝 0) := by
  have k : Tendsto (fun q : ℝ => (S - 1) ^ 2 / Real.log S * (1 / (1 + q) ^ 2)) atTop (𝓝 0) := by
    have := ((inv_tendsto 1).pow 2).const_mul ((S - 1) ^ 2 / Real.log S)
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds k ?_ ?_
  · filter_upwards [eventually_ge_atTop 0] with q hq using weight_nonneg hS hq
  · filter_upwards [eventually_ge_atTop 0] with q hq using weight_le hS hq

theorem add_deriv (c q : ℝ) : HasDerivAt (fun q => c + q) 1 q := (hasDerivAt_id' q).const_add c

theorem cubic_deriv {q : ℝ} (hq : 0 ≤ q) : HasDerivAt (fun q => 2 / √(1 + q)) (-cubic q) q := by
  have p : 0 < 1 + q := by linarith
  have s := Real.sqrt_pos.mpr p
  refine ((hasDerivAt_const q (2 : ℝ)).div ((add_deriv 1 q).sqrt p.ne') s.ne' :).congr_deriv ?_
  have e : √(1 + q) ^ 2 = 1 + q := Real.sq_sqrt p.le
  unfold cubic
  rw [e]; field_simp; ring

theorem square_deriv {q : ℝ} (hq : 0 ≤ q) :
    HasDerivAt (fun q => 1 / (1 + q)) (-(1 / (1 + q) ^ 2)) q := by
  have p : 0 < 1 + q := by linarith
  refine ((hasDerivAt_const q (1 : ℝ)).div (add_deriv 1 q) p.ne' :).congr_deriv ?_
  ring

theorem outer_deriv {S : ℝ} (hS : 1 < S) {q : ℝ} (hq : 0 ≤ q) :
    HasDerivAt (fun q => (S - 1) ^ 2 / (S + q) ^ 2) (-(2 * (S - 1) ^ 2 / (S + q) ^ 3)) q := by
  have p : 0 < S + q := by linarith
  refine ((hasDerivAt_const q ((S - 1) ^ 2)).div ((add_deriv S q).pow 2)
    (pow_pos p 2).ne' :).congr_deriv ?_
  simp only [Pi.pow_apply]
  field_simp; ring

section Plane
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  (L : E ≃L[ℝ] F)

/-- The constant `C` computes radial integrals in the coordinates `L`. -/
def IsRadial (C : ℝ) : Prop := 0 ≤ C ∧ ∀ f g : ℝ → ℝ, (∀ q, 0 ≤ q → 0 ≤ f q) →
  (∀ q, 0 ≤ q → HasDerivAt g (-f q) q) → Tendsto g atTop (𝓝 0) →
    Integrable (fun x : E => f (‖L x‖ ^ 2)) ∧ ∫ x : E, f (‖L x‖ ^ 2) = C * g 0

variable {L} {C : ℝ} (hC : IsRadial L C) {S : ℝ} (hS : 1 < S)

include hC hS in
theorem integral_decay : Integrable (fun x : E => decay S (‖L x‖ ^ 2)) ∧
    ∫ x : E, decay S (‖L x‖ ^ 2) ≤ C := by
  obtain ⟨i, e⟩ := hC.2 (decay S) (weight S) (fun q => decay_nonneg hS)
    (fun q => weight_deriv hS) (weight_vanishes hS)
  exact ⟨i, e.trans_le (mul_le_of_le_one_right hC.1 (weight_zero_le hS))⟩

include hC in
theorem integral_cubic : Integrable (fun x : E => cubic (‖L x‖ ^ 2)) ∧
    ∫ x : E, cubic (‖L x‖ ^ 2) = C * 2 := by
  have k := hC.2 cubic (fun q => 2 / √(1 + q)) (fun q hq => by unfold cubic; positivity)
    (fun q => cubic_deriv) (by
      have := (Real.tendsto_sqrt_atTop.comp
        (tendsto_atTop_add_const_left atTop (1 : ℝ) tendsto_id)).inv_tendsto_atTop.const_mul 2
      simpa [div_eq_mul_inv] using this)
  simpa using k

include hC in
theorem integral_square : Integrable (fun x : E => 1 / (1 + ‖L x‖ ^ 2) ^ 2) ∧
    ∫ x : E, 1 / (1 + ‖L x‖ ^ 2) ^ 2 = C := by
  have k := hC.2 (fun q => 1 / (1 + q) ^ 2) (fun q => 1 / (1 + q)) (fun q hq => by positivity)
    (fun q => square_deriv) (inv_tendsto 1)
  simpa using k

include hC hS in
theorem integral_outer : Integrable (fun x : E => 2 * (S - 1) ^ 2 / (S + ‖L x‖ ^ 2) ^ 3) ∧
    ∫ x : E, 2 * (S - 1) ^ 2 / (S + ‖L x‖ ^ 2) ^ 3 ≤ C := by
  obtain ⟨i, e⟩ := hC.2 (fun q => 2 * (S - 1) ^ 2 / (S + q) ^ 3)
    (fun q => (S - 1) ^ 2 / (S + q) ^ 2)
    (fun q hq => by have : 0 < S + q := by linarith
                    positivity)
    (fun q => outer_deriv hS) (by
      have := ((inv_tendsto S).pow 2).const_mul ((S - 1) ^ 2)
      simpa [div_eq_mul_inv] using this)
  refine ⟨i, e.trans_le (mul_le_of_le_one_right hC.1 ?_)⟩
  rw [add_zero]
  exact (div_le_one (by positivity)).mpr (pow_le_pow_left₀ (by linarith) (by linarith) 2)

theorem decay_measurable (S : ℝ) : Measurable (decay S) := by unfold decay; fun_prop

theorem rate_measurable (S : ℝ) : Measurable (rate S) := by unfold rate; fun_prop

theorem weight_measurable (S : ℝ) : Measurable (weight S) := by unfold weight; fun_prop

theorem cubic_measurable : Measurable cubic := by unfold cubic; fun_prop

omit [FiniteDimensional ℝ E] in
theorem coords_measurable (L : E ≃L[ℝ] F) : Measurable fun x : E => ‖L x‖ ^ 2 :=
  (L.continuous.norm.pow 2).measurable

include hC hS in
theorem weight_integrable : Integrable fun x : E => weight S (‖L x‖ ^ 2) := by
  refine ((integral_square hC).1.const_mul ((S - 1) ^ 2 / Real.log S)).mono'
    ((weight_measurable S).comp (coords_measurable L)).aestronglyMeasurable (.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (weight_nonneg hS (sq_nonneg _))]
  exact weight_le hS (sq_nonneg _)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem path_eq (L : E ≃L[ℝ] F) (v x : E) (t : ℝ) :
    path (‖L x‖ ^ 2) ⟪L x, L v⟫ (‖L v‖ ^ 2) t = ‖L (-(t • v) + x)‖ ^ 2 := by
  rw [map_add, map_neg, map_smul, neg_add_eq_sub, norm_sub_sq_real, real_inner_smul_right,
    norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  unfold path; ring

/-- The error of Taylor's formula for the step `v` at the point `x`. -/
def error (L : E ≃L[ℝ] F) (S : ℝ) (v x : E) : ℝ :=
  gap S (‖L x‖ ^ 2) ⟪L x, L v⟫ (‖L v‖ ^ 2)

theorem error_measurable (L : E ≃L[ℝ] F) (S : ℝ) :
    Measurable fun p : E × E => error L S p.1 p.2 := by
  have m1 : Measurable fun p : E × E => ‖L p.2‖ ^ 2 := (coords_measurable L).comp measurable_snd
  have m2 : Measurable fun p : E × E => ‖L p.1‖ ^ 2 := (coords_measurable L).comp measurable_fst
  have m3 : Measurable fun p : E × E => ⟪L p.2, L p.1⟫ :=
    ((L.continuous.comp continuous_snd).inner (L.continuous.comp continuous_fst)).measurable
  have d := (decay_measurable S).comp m1
  have r := (rate_measurable S).comp m1
  unfold error gap
  exact (((((weight_measurable S).comp ((m1.sub (m3.const_mul 2)).add m2)).sub
    ((weight_measurable S).comp m1)).sub ((m3.const_mul 2).mul d)).sub
      (((m3.pow_const 2).const_mul 2).mul (d.mul r))).add (m2.mul d)

/-- Averages over a segment have the same integral. -/
theorem lintegral_segment (L : E ≃L[ℝ] F) {f : ℝ → ℝ} (mf : Measurable f)
    (f0 : ∀ q, 0 ≤ q → 0 ≤ f q) (jf : Integrable fun x : E => f (‖L x‖ ^ 2)) (v : E)
    (cf : ∀ x, Continuous fun t => f (path (‖L x‖ ^ 2) ⟪L x, L v⟫ (‖L v‖ ^ 2) t)) {K : ℝ}
    (K0 : 0 ≤ K) :
    ∫⁻ x : E, ENNReal.ofReal (∫ t in (0 : ℝ)..1,
      K * f (path (‖L x‖ ^ 2) ⟪L x, L v⟫ (‖L v‖ ^ 2) t)) =
        ENNReal.ofReal (K * ∫ x : E, f (‖L x‖ ^ 2)) := by
  have n0 (x : E) (t : ℝ) : 0 ≤ K * f (path (‖L x‖ ^ 2) ⟪L x, L v⟫ (‖L v‖ ^ 2) t) := by
    rw [path_eq]; exact mul_nonneg K0 (f0 _ (sq_nonneg _))
  have one (x : E) : ENNReal.ofReal (∫ t in (0 : ℝ)..1,
      K * f (path (‖L x‖ ^ 2) ⟪L x, L v⟫ (‖L v‖ ^ 2) t)) =
      ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (K * f (‖L (-(t • v) + x)‖ ^ 2)) := by
    have j : IntegrableOn (fun t => K * f (path (‖L x‖ ^ 2) ⟪L x, L v⟫ (‖L v‖ ^ 2) t))
        (Ioc 0 1) := ((continuous_const.mul (cf x)).intervalIntegrable 0 1).1
    rw [intervalIntegral.integral_of_le zero_le_one,
      ofReal_integral_eq_lintegral_ofReal j (.of_forall fun t => n0 x t)]
    simp only [path_eq]
  simp only [one]
  have meas : Measurable fun p : E × ℝ =>
      ENNReal.ofReal (K * f (‖L (-(p.2 • v) + p.1)‖ ^ 2)) := by
    have : Continuous fun p : E × ℝ => ‖L (-(p.2 • v) + p.1)‖ ^ 2 := by fun_prop
    exact ((mf.comp this.measurable).const_mul K).ennreal_ofReal
  rw [lintegral_lintegral_swap meas.aemeasurable]
  have two (t : ℝ) : ∫⁻ x : E, ENNReal.ofReal (K * f (‖L (-(t • v) + x)‖ ^ 2)) =
      ENNReal.ofReal (K * ∫ x : E, f (‖L x‖ ^ 2)) := by
    rw [lintegral_add_left_eq_self (fun x : E => ENNReal.ofReal (K * f (‖L x‖ ^ 2))),
      ← integral_const_mul, ofReal_integral_eq_lintegral_ofReal (jf.const_mul K)
        (.of_forall fun x => mul_nonneg K0 (f0 _ (sq_nonneg _)))]
  simp only [two]
  rw [setLIntegral_const, Real.volume_Ioc]
  simp

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem segment_facts (L : E ≃L[ℝ] F) (v x : E) :
    ⟪L x, L v⟫ ^ 2 ≤ ‖L x‖ ^ 2 * ‖L v‖ ^ 2 ∧
      ∀ t, 0 ≤ path (‖L x‖ ^ 2) ⟪L x, L v⟫ (‖L v‖ ^ 2) t := by
  refine ⟨?_, fun t => by rw [path_eq]; exact sq_nonneg _⟩
  rw [← mul_pow, ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2

include hC hS in
/-- The error has integral at most a multiple of the squared step. -/
theorem lintegral_gap (v : E) :
    ∫⁻ x, ENNReal.ofReal |error L S v x| ≤ ENNReal.ofReal (21 * C * ‖L v‖ ^ 2) := by
  obtain ⟨i, le⟩ := integral_decay hC hS
  have e0 := sq_nonneg ‖L v‖
  have D0 (q : ℝ) (hq : 0 ≤ q) := decay_nonneg hS hq
  have I0 : 0 ≤ ∫ x : E, decay S (‖L x‖ ^ 2) := integral_nonneg fun x => D0 _ (sq_nonneg _)
  have m7 : Measurable fun x : E => ENNReal.ofReal (7 * ‖L v‖ ^ 2 * decay S (‖L x‖ ^ 2)) :=
    (((decay_measurable S).comp (coords_measurable L)).const_mul _).ennreal_ofReal
  calc _ ≤ ∫⁻ x : E, (ENNReal.ofReal (∫ t in (0 : ℝ)..1, 14 * ‖L v‖ ^ 2 *
          decay S (path (‖L x‖ ^ 2) ⟪L x, L v⟫ (‖L v‖ ^ 2) t)) +
          ENNReal.ofReal (7 * ‖L v‖ ^ 2 * decay S (‖L x‖ ^ 2))) := by
        refine lintegral_mono fun x => ?_
        obtain ⟨cs, hP⟩ := segment_facts L v x
        refine (ENNReal.ofReal_le_ofReal (gap_le hS hP e0 cs)).trans ENNReal.ofReal_add_le
    _ = ENNReal.ofReal (14 * ‖L v‖ ^ 2 * ∫ x : E, decay S (‖L x‖ ^ 2)) +
          ENNReal.ofReal (7 * ‖L v‖ ^ 2 * ∫ x : E, decay S (‖L x‖ ^ 2)) := by
        rw [lintegral_add_right _ m7, lintegral_segment L (decay_measurable S) D0 i v
          (fun x => (segment_continuous hS (segment_facts L v x).2).1) (by positivity),
          ← integral_const_mul (7 * ‖L v‖ ^ 2), ofReal_integral_eq_lintegral_ofReal (i.const_mul _)
            (.of_forall fun x => mul_nonneg (by positivity) (D0 _ (sq_nonneg _)))]
    _ ≤ _ := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        nlinarith [mul_le_mul_of_nonneg_left le e0]

include hC hS in
/-- The error of each step tends to zero. -/
theorem lintegral_gap' (v : E) : ∫⁻ x, ENNReal.ofReal |error L S v x| ≤
    ENNReal.ofReal (264 * C * (‖L v‖ ^ 2 * √(‖L v‖ ^ 2)) * (1 / Real.log S)) := by
  obtain ⟨i, eq⟩ := integral_cubic hC
  have l : 0 < Real.log S := Real.log_pos hS
  have e0 := sq_nonneg ‖L v‖
  calc _ ≤ ∫⁻ x : E, ENNReal.ofReal (∫ t in (0 : ℝ)..1,
          132 * (‖L v‖ ^ 2 * √(‖L v‖ ^ 2)) / Real.log S *
            cubic (path (‖L x‖ ^ 2) ⟪L x, L v⟫ (‖L v‖ ^ 2) t)) := by
        refine lintegral_mono fun x => ?_
        obtain ⟨cs, hP⟩ := segment_facts L v x
        exact ENNReal.ofReal_le_ofReal (gap_le' hS hP e0 cs)
    _ = _ := by
        rw [lintegral_segment L cubic_measurable (fun q hq => by unfold cubic; positivity) i v
          (fun x => (segment_continuous hS (segment_facts L v x).2).2.2.2) (by positivity), eq]
        congr 1; ring

/-! ### The average change -/

variable {α : Type*} [MeasurableSpace α] {m : Measure α} [IsProbabilityMeasure m] {ξ : α → E}
  (mξ : Measurable ξ) (hξ : MemLp ξ 2 m) (mean : ∫ a, ξ a ∂m = 0)
  (cov : ∀ y, ∫ a, ⟪y, L (ξ a)⟫ ^ 2 ∂m = ‖y‖ ^ 2) (tr : ∫ a, ‖L (ξ a)‖ ^ 2 ∂m = 2)

include hS mξ hξ mean cov tr in
/-- The average change is the average error and the Laplacian. -/
theorem average_eq (x : E) :
    ∫ a, weight S (‖L (-ξ a + x)‖ ^ 2) ∂m - weight S (‖L x‖ ^ 2) =
      ∫ a, error L S (ξ a) x ∂m +
        2 * decay S (‖L x‖ ^ 2) * (‖L x‖ ^ 2 * rate S (‖L x‖ ^ 2) - 1) := by
  have hL : MemLp (fun a => L (ξ a)) 2 m := hξ.continuousLinearMap_comp (L : E →L[ℝ] F)
  have i1 : Integrable (fun a => L (ξ a)) m := hL.integrable one_le_two
  have j1 : Integrable (fun a => ⟪L x, L (ξ a)⟫) m := i1.const_inner _
  have j2 : Integrable (fun a => ⟪L x, L (ξ a)⟫ ^ 2) m := (hL.const_inner (L x)).integrable_sq
  have j3 : Integrable (fun a => ‖L (ξ a)‖ ^ 2) m := hL.norm.integrable_sq
  have z : ∫ a, ⟪L x, L (ξ a)⟫ ∂m = 0 := by
    have : FiniteDimensional ℝ F := L.toLinearEquiv.finiteDimensional
    have : CompleteSpace F := FiniteDimensional.completeSpace ℝ F
    rw [integral_inner i1, L.integral_comp_comm, mean, map_zero, inner_zero_right]
  have j0 : Integrable (fun a => weight S (‖L (-ξ a + x)‖ ^ 2)) m := by
    refine (integrable_const ((S - 1) ^ 2 / Real.log S)).mono' ((weight_measurable S).comp
      ((coords_measurable L).comp (mξ.neg.add_const x))).aestronglyMeasurable
        (.of_forall fun a => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (weight_nonneg hS (sq_nonneg _))]
    refine (weight_le hS (sq_nonneg _)).trans (mul_le_of_le_one_right
      (div_nonneg (sq_nonneg _) (Real.log_pos hS).le) ?_)
    rw [div_le_one (by positivity)]
    exact one_le_pow₀ (by linarith [sq_nonneg ‖L (-ξ a + x)‖])
  have form (a) : error L S (ξ a) x = weight S (‖L (-ξ a + x)‖ ^ 2) - weight S (‖L x‖ ^ 2) -
      2 * decay S (‖L x‖ ^ 2) * ⟪L x, L (ξ a)⟫ -
      2 * (decay S (‖L x‖ ^ 2) * rate S (‖L x‖ ^ 2)) * ⟪L x, L (ξ a)⟫ ^ 2 +
      decay S (‖L x‖ ^ 2) * ‖L (ξ a)‖ ^ 2 := by
    have p := path_eq L (ξ a) x 1
    rw [one_smul] at p
    rw [← p]
    unfold error gap path; ring_nf
  simp only [form]
  have k1 : Integrable (fun a => weight S (‖L (-ξ a + x)‖ ^ 2) - weight S (‖L x‖ ^ 2)) m :=
    j0.sub (integrable_const _)
  have k2 : Integrable (fun a => weight S (‖L (-ξ a + x)‖ ^ 2) - weight S (‖L x‖ ^ 2) -
      2 * decay S (‖L x‖ ^ 2) * ⟪L x, L (ξ a)⟫) m := k1.sub (j1.const_mul _)
  have k3 : Integrable (fun a => weight S (‖L (-ξ a + x)‖ ^ 2) - weight S (‖L x‖ ^ 2) -
      2 * decay S (‖L x‖ ^ 2) * ⟪L x, L (ξ a)⟫ -
      2 * (decay S (‖L x‖ ^ 2) * rate S (‖L x‖ ^ 2)) * ⟪L x, L (ξ a)⟫ ^ 2) m :=
    k2.sub (j2.const_mul _)
  rw [integral_add k3 (j3.const_mul _), integral_sub k2 (j2.const_mul _),
    integral_sub k1 (j1.const_mul _), integral_sub j0 (integrable_const _), integral_const_mul,
    integral_const_mul, integral_const_mul, tr, cov, z, integral_const, probReal_univ, one_smul]
  ring

/-- The weights tend to one. -/
theorem weight_tendsto {q : ℝ} (hq : 0 ≤ q) :
    Tendsto (fun n : ℕ => weight (n + 2) q) atTop (𝓝 1) := by
  have lg := log_tendsto
  have low : Tendsto (fun n : ℕ => 1 - (Real.log (1 + q) + 1) * (1 / Real.log ((n : ℝ) + 2))) atTop
      (𝓝 1) := by simpa using (lg.const_mul (Real.log (1 + q) + 1)).const_sub 1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le low tendsto_const_nhds (fun n => ?_) fun n => ?_
  all_goals
    have n0 : (0 : ℝ) ≤ n := n.cast_nonneg
    have hS : (1 : ℝ) < n + 2 := by linarith
    have l := Real.log_pos hS
    have p1 : 0 < 1 + q := by linarith
    have p2 : 0 < (n : ℝ) + 2 + q := by linarith
    have r0 : 0 ≤ ((n : ℝ) + 2 - 1) / (n + 2 + q) := div_nonneg (by linarith) p2.le
    have r1 : ((n : ℝ) + 2 - 1) / (n + 2 + q) ≤ 1 := (div_le_one p2).mpr (by linarith)
    simp only [weight]
  · rw [le_div_iff₀ l, sub_mul, mul_assoc, one_div_mul_cancel l.ne', Real.log_div p2.ne' p1.ne']
    have := Real.log_le_log (by linarith : (0 : ℝ) < n + 2) (by linarith : (n : ℝ) + 2 ≤ n + 2 + q)
    linarith
  · rw [div_le_one l]
    have : Real.log (((n : ℝ) + 2 + q) / (1 + q)) ≤ Real.log (n + 2) := by
      refine Real.log_le_log (div_pos p2 p1) ((div_le_iff₀ p1).mpr ?_)
      nlinarith
    linarith

include hC mξ hξ mean cov tr in
/-- **Logarithmic weights change little on average** in the plane. -/
theorem plane_change : Tendsto (fun n : ℕ =>
    ∫ x : E, |∫ a, weight (n + 2) (‖L (-ξ a + x)‖ ^ 2) ∂m - weight (n + 2) (‖L x‖ ^ 2)|)
      atTop (𝓝 0) := by
  have hS (n : ℕ) : (1 : ℝ) < n + 2 := by have : (0 : ℝ) ≤ n := n.cast_nonneg; linarith
  have lg := log_tendsto
  have hL : MemLp (fun a => L (ξ a)) 2 m := hξ.continuousLinearMap_comp (L : E →L[ℝ] F)
  have mer (n : ℕ) : Measurable fun p : E × α =>
      ENNReal.ofReal |error L (n + 2) (ξ p.2) p.1| :=
    (continuous_abs.measurable.comp ((error_measurable L (n + 2)).comp
      ((mξ.comp measurable_snd).prodMk measurable_fst))).ennreal_ofReal
  let e (n : ℕ) (a : α) : ℝ≥0∞ := ∫⁻ x, ENNReal.ofReal |error L (n + 2) (ξ a) x|
  have lim : Tendsto (fun n => ∫⁻ a, e n a ∂m) atTop (𝓝 0) := by
    have k := tendsto_lintegral_of_dominated_convergence (μ := m) (F := e) (f := fun _ => 0)
      (fun a => ENNReal.ofReal (21 * C * ‖L (ξ a)‖ ^ 2)) (fun n => (mer n).lintegral_prod_left')
      (fun n => .of_forall fun a => lintegral_gap hC (hS n) (ξ a))
      (Integrable.lintegral_lt_top (hL.norm.integrable_sq.const_mul (21 * C))).ne
      (.of_forall fun a => ?_)
    · rwa [lintegral_zero] at k
    · have t := ENNReal.tendsto_ofReal
        (lg.const_mul (264 * C * (‖L (ξ a)‖ ^ 2 * √(‖L (ξ a)‖ ^ 2))))
      rw [mul_zero, ENNReal.ofReal_zero] at t
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds t (fun _ => zero_le)
        fun n => lintegral_gap' hC (hS n) (ξ a)
  let D (n : ℕ) (x : E) : ℝ := 2 * decay (n + 2) (‖L x‖ ^ 2) *
    (‖L x‖ ^ 2 * rate (n + 2) (‖L x‖ ^ 2) - 1)
  have mD (n) : Measurable (D n) := by
    have q := coords_measurable L
    exact (((decay_measurable _).comp q).const_mul 2).mul
      ((q.mul ((rate_measurable _).comp q)).sub_const 1)
  have lap (n : ℕ) : ∫⁻ x, ENNReal.ofReal |D n x| ≤
      ENNReal.ofReal (4 * C * (1 / Real.log ((n : ℝ) + 2))) := by
    obtain ⟨i1, h1⟩ := integral_square hC
    obtain ⟨i2, h2⟩ := integral_outer hC (hS n)
    have l := Real.log_pos (hS n)
    have i3 : Integrable (fun x : E => 2 / Real.log ((n : ℝ) + 2) * (1 / (1 + ‖L x‖ ^ 2) ^ 2 +
        2 * ((n : ℝ) + 2 - 1) ^ 2 / (n + 2 + ‖L x‖ ^ 2) ^ 3)) := (i1.add i2).const_mul _
    refine (lintegral_mono fun x => ENNReal.ofReal_le_ofReal
      (laplace_le (hS n) (sq_nonneg ‖L x‖))).trans ?_
    rw [← ofReal_integral_eq_lintegral_ofReal i3 (.of_forall fun x => by
      have : (0 : ℝ) < n + 2 + ‖L x‖ ^ 2 := by have := hS n; positivity
      simp only [Pi.zero_apply]; positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [integral_const_mul, integral_add i1 i2, h1]
    calc _ ≤ 2 / Real.log ((n : ℝ) + 2) * (C + C) := by gcongr
      _ = _ := by ring
  have t2 : Tendsto (fun n : ℕ => ENNReal.ofReal (4 * C * (1 / Real.log ((n : ℝ) + 2)))) atTop
      (𝓝 0) := by simpa using ENNReal.tendsto_ofReal (lg.const_mul (4 * C))
  have bound (n : ℕ) : ∫⁻ x : E, ENNReal.ofReal |∫ a, weight (n + 2) (‖L (-ξ a + x)‖ ^ 2) ∂m -
      weight (n + 2) (‖L x‖ ^ 2)| ≤ ∫⁻ a, e n a ∂m +
        ENNReal.ofReal (4 * C * (1 / Real.log ((n : ℝ) + 2))) := by
    rw [show ∫⁻ a, e n a ∂m = ∫⁻ x, ∫⁻ a, ENNReal.ofReal |error L (n + 2) (ξ a) x| ∂m from
      (lintegral_lintegral_swap (mer n).aemeasurable).symm]
    refine le_trans ?_ (add_le_add_right (lap n) _)
    have mD' : Measurable fun x => ENNReal.ofReal |D n x| :=
      (continuous_abs.measurable.comp (mD n)).ennreal_ofReal
    rw [← lintegral_add_right _ mD']
    refine lintegral_mono fun x => ?_
    rw [average_eq (hS n) mξ hξ mean cov tr x]
    refine (ENNReal.ofReal_le_ofReal (abs_add_le _ _)).trans (ENNReal.ofReal_add_le.trans ?_)
    refine add_le_add_left ?_ _
    simp only [← Real.eNorm_eq_ofReal_abs]
    exact eNorm_integral_le_lintegral_eNorm _
  have total := lim.add t2
  rw [add_zero] at total
  have k := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds total (fun _ => zero_le) bound)
  refine k.congr fun n => ?_
  have m1 : Measurable fun x : E => |∫ a, weight (n + 2) (‖L (-ξ a + x)‖ ^ 2) ∂m -
      weight (n + 2) (‖L x‖ ^ 2)| := by
    have j : Measurable fun p : E × α => weight (n + 2) (‖L (-ξ p.2 + p.1)‖ ^ 2) :=
      (weight_measurable _).comp ((coords_measurable L).comp
        ((mξ.comp measurable_snd).neg.add measurable_fst))
    exact continuous_abs.measurable.comp ((j.stronglyMeasurable.integral_prod_right').measurable.sub
      ((weight_measurable _).comp (coords_measurable L)))
  exact (integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ => abs_nonneg _)
    m1.aestronglyMeasurable).symm

end Plane
end
end Energy
