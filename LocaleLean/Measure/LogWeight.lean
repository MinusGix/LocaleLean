/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! # Logarithmic weights for the plane

For `S > 1` and `q ≥ 0` let

`weight S q = (log ((S + q) / (1 + q)) - (S - 1) / (S + q)) / log S`.

As a function of `q = |x| ^ 2` in the plane it is nonnegative and integrable, and it tends to
one as `S` grows. Its derivative is `- decay S q` with
`decay S q = (S - 1) ^ 2 / (log S * ((1 + q) * (S + q) ^ 2))`.

This file has the pointwise facts: the derivatives along a segment, and the two bounds for the
error `gap` of the second order Taylor formula (`gap_le`, `gap_le'`). It also computes
integrals of radial functions in the plane from an antiderivative in `q` (`radial`).
-/

open MeasureTheory Filter Topology Set
open scoped RealInnerProductSpace

namespace Energy
noncomputable section

/-! ### Taylor's formula with an integral bound -/

/-- A function changes on `[0, 1]` by at most the integral of its derivative. -/
theorem change_le {f f' : ℝ → ℝ} (hf : ∀ t, HasDerivAt f (f' t) t) (cf : Continuous f') {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : |f t - f 0| ≤ ∫ s in (0 : ℝ)..1, |f' s| := by
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hf s)
    (cf.intervalIntegrable 0 t)]
  refine (intervalIntegral.abs_integral_le_integral_abs ht.1).trans ?_
  exact intervalIntegral.integral_mono_interval (μ := volume) le_rfl ht.1 ht.2
    (.of_forall fun s => abs_nonneg (f' s)) (cf.abs.intervalIntegrable 0 1)

/-- A function whose derivative is at most `J` on `[0, 1]` changes by at most `J`. -/
theorem change_le_const {f f' : ℝ → ℝ} (hf : ∀ t, HasDerivAt f (f' t) t) (cf : Continuous f')
    {J : ℝ} (hJ : ∀ t ∈ Icc (0 : ℝ) 1, |f' t| ≤ J) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    |f t - f 0| ≤ J := by
  refine (change_le hf cf ht).trans ?_
  have := intervalIntegral.integral_mono_on (μ := volume) (zero_le_one (α := ℝ))
    (cf.abs.intervalIntegrable 0 1) (intervalIntegrable_const (c := J)) hJ
  simpa using this

theorem taylor_two {f f1 f2 : ℝ → ℝ} (h1 : ∀ t, HasDerivAt f (f1 t) t)
    (h2 : ∀ t, HasDerivAt f1 (f2 t) t) (c2 : Continuous f2) :
    |f 1 - f 0 - f1 0| ≤ ∫ s in (0 : ℝ)..1, |f2 s| := by
  have c1 : Continuous f1 := continuous_iff_continuousAt.mpr fun t => (h2 t).continuousAt
  have k := change_le_const (f := fun t => f t - t * f1 0) (f' := fun t => f1 t - f1 0)
    (fun t => ((h1 t).sub ((hasDerivAt_id' t).mul_const (f1 0)) :).congr_deriv (by ring))
    (c1.sub continuous_const) (fun t ht => change_le h2 c2 ht) (right_mem_Icc.mpr zero_le_one)
  simpa [sub_right_comm] using k

theorem taylor_three {f f1 f2 f3 : ℝ → ℝ} (h1 : ∀ t, HasDerivAt f (f1 t) t)
    (h2 : ∀ t, HasDerivAt f1 (f2 t) t) (h3 : ∀ t, HasDerivAt f2 (f3 t) t) (c3 : Continuous f3) :
    |f 1 - f 0 - f1 0 - f2 0 / 2| ≤ ∫ s in (0 : ℝ)..1, |f3 s| := by
  have c1 : Continuous f1 := continuous_iff_continuousAt.mpr fun t => (h2 t).continuousAt
  have c2 : Continuous f2 := continuous_iff_continuousAt.mpr fun t => (h3 t).continuousAt
  have low (t) (ht : t ∈ Icc (0 : ℝ) 1) :
      |f1 t - f1 0 - t * f2 0| ≤ ∫ s in (0 : ℝ)..1, |f3 s| := by
    have k := change_le_const (f := fun t => f1 t - t * f2 0) (f' := fun t => f2 t - f2 0)
      (fun t => ((h2 t).sub ((hasDerivAt_id' t).mul_const (f2 0)) :).congr_deriv (by ring))
      (c2.sub continuous_const) (fun t ht => change_le h3 c3 ht) ht
    simpa [sub_right_comm] using k
  have k := change_le_const (f := fun t => f t - t * f1 0 - t ^ 2 / 2 * f2 0)
    (f' := fun t => f1 t - f1 0 - t * f2 0)
    (fun t => (((h1 t).sub ((hasDerivAt_id' t).mul_const (f1 0))).sub
      (((hasDerivAt_pow 2 t).div_const 2).mul_const (f2 0)) :).congr_deriv (by
        push_cast; ring))
    ((c1.sub continuous_const).sub (continuous_id.mul continuous_const)) low
    (right_mem_Icc.mpr zero_le_one)
  have e : f 1 - f 0 - f1 0 - f2 0 / 2 = f 1 - 1 * f1 0 - 1 ^ 2 / 2 * f2 0 -
      (f 0 - 0 * f1 0 - 0 ^ 2 / 2 * f2 0) := by ring
  rw [e]; exact k

/-! ### The weight -/

/-- The weight as a function of the squared distance. -/
def weight (S q : ℝ) : ℝ := (Real.log ((S + q) / (1 + q)) - (S - 1) / (S + q)) / Real.log S

/-- Minus its derivative. -/
def decay (S q : ℝ) : ℝ := (S - 1) ^ 2 / (Real.log S * ((1 + q) * (S + q) ^ 2))

/-- Minus the logarithmic derivative of `decay`. -/
def rate (S q : ℝ) : ℝ := 1 / (1 + q) + 2 / (S + q)

/-- Minus the derivative of `rate`. -/
def rate' (S q : ℝ) : ℝ := 1 / (1 + q) ^ 2 + 2 / (S + q) ^ 2

variable {S : ℝ} (hS : 1 < S)

include hS in
theorem weight_deriv {q : ℝ} (hq : 0 ≤ q) : HasDerivAt (weight S) (-decay S q) q := by
  have l : 0 < Real.log S := Real.log_pos hS
  have p1 : 0 < 1 + q := by linarith
  have p2 : 0 < S + q := by linarith
  have d1 : HasDerivAt (fun q => 1 + q) 1 q := (hasDerivAt_id q).const_add 1
  have d2 : HasDerivAt (fun q => S + q) 1 q := (hasDerivAt_id q).const_add S
  have k := (((d2.div d1 p1.ne').log (div_pos p2 p1).ne').sub
    ((hasDerivAt_const q (S - 1)).div d2 p2.ne')).div_const (Real.log S)
  refine (k :).congr_deriv ?_
  unfold decay
  simp only [Pi.div_apply]
  field_simp
  ring

include hS in
theorem decay_deriv {q : ℝ} (hq : 0 ≤ q) :
    HasDerivAt (decay S) (-(decay S q * rate S q)) q := by
  have l : 0 < Real.log S := Real.log_pos hS
  have p1 : 0 < 1 + q := by linarith
  have p2 : 0 < S + q := by linarith
  have d1 : HasDerivAt (fun q => 1 + q) 1 q := (hasDerivAt_id q).const_add 1
  have d2 : HasDerivAt (fun q => S + q) 1 q := (hasDerivAt_id q).const_add S
  have k := (hasDerivAt_const q ((S - 1) ^ 2)).div
    ((d1.mul (d2.pow 2)).const_mul (Real.log S)) (by
      simp only [Pi.mul_apply, Pi.pow_apply]; positivity)
  refine (k :).congr_deriv ?_
  unfold decay rate
  simp only [Pi.mul_apply, Pi.pow_apply]
  field_simp
  ring

include hS in
theorem rate_deriv {q : ℝ} (hq : 0 ≤ q) : HasDerivAt (rate S) (-rate' S q) q := by
  have p1 : 0 < 1 + q := by linarith
  have p2 : 0 < S + q := by linarith
  have d1 : HasDerivAt (fun q => 1 + q) 1 q := (hasDerivAt_id q).const_add 1
  have d2 : HasDerivAt (fun q => S + q) 1 q := (hasDerivAt_id q).const_add S
  have k := ((hasDerivAt_const q (1 : ℝ)).div d1 p1.ne').add
    ((hasDerivAt_const q (2 : ℝ)).div d2 p2.ne')
  refine (k :).congr_deriv ?_
  unfold rate'
  ring

include hS in
theorem weight_nonneg {q : ℝ} (hq : 0 ≤ q) : 0 ≤ weight S q := by
  have p1 : 0 < 1 + q := by linarith
  have p2 : 0 < S + q := by linarith
  refine div_nonneg (sub_nonneg.mpr ?_) (Real.log_pos hS).le
  have k := Real.one_sub_inv_le_log_of_pos (div_pos p2 p1)
  have e : 1 - ((S + q) / (1 + q))⁻¹ = (S - 1) / (S + q) := by field_simp; ring
  rwa [e] at k

include hS in
theorem weight_le {q : ℝ} (hq : 0 ≤ q) :
    weight S q ≤ (S - 1) ^ 2 / Real.log S * (1 / (1 + q) ^ 2) := by
  have l : 0 < Real.log S := Real.log_pos hS
  have p1 : 0 < 1 + q := by linarith
  have p2 : 0 < S + q := by linarith
  have k := Real.log_le_sub_one_of_pos (div_pos p2 p1)
  have e : (S + q) / (1 + q) - 1 - (S - 1) / (S + q) = (S - 1) ^ 2 / ((1 + q) * (S + q)) := by
    field_simp; ring
  have m : (S - 1) ^ 2 / ((1 + q) * (S + q)) ≤ (S - 1) ^ 2 / (1 + q) ^ 2 := by
    refine div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) ?_
    rw [sq]
    exact mul_le_mul_of_nonneg_left (by linarith) p1.le
  unfold weight
  rw [div_le_iff₀ l]
  calc _ ≤ (S + q) / (1 + q) - 1 - (S - 1) / (S + q) := by linarith
    _ ≤ (S - 1) ^ 2 / (1 + q) ^ 2 := e.trans_le m
    _ = _ := by field_simp

include hS in
theorem weight_zero_le : weight S 0 ≤ 1 := by
  have l : 0 < Real.log S := Real.log_pos hS
  unfold weight
  rw [div_le_one l, add_zero, add_zero, div_one]
  have : 0 ≤ (S - 1) / S := div_nonneg (by linarith) (by linarith)
  linarith

include hS in
theorem decay_nonneg {q : ℝ} (hq : 0 ≤ q) : 0 ≤ decay S q := by
  have l : 0 < Real.log S := Real.log_pos hS
  unfold decay; positivity

include hS in
theorem decay_le {q : ℝ} (hq : 0 ≤ q) : decay S q ≤ 1 / Real.log S * (1 / (1 + q)) := by
  have l : 0 < Real.log S := Real.log_pos hS
  have p1 : 0 < 1 + q := by linarith
  have p2 : 0 < S + q := by linarith
  have k : (S - 1) ^ 2 ≤ (S + q) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  unfold decay
  rw [div_le_iff₀ (by positivity)]
  field_simp
  exact k

include hS in
theorem rate_bounds {q : ℝ} (hq : 0 ≤ q) : 0 ≤ rate S q ∧ rate S q ≤ 3 / (1 + q) ∧
    0 ≤ rate' S q ∧ rate' S q ≤ 3 / (1 + q) ^ 2 := by
  have p1 : 0 < 1 + q := by linarith
  have p2 : 0 < S + q := by linarith
  have le : 1 + q ≤ S + q := by linarith
  have a : 2 / (S + q) ≤ 2 / (1 + q) := div_le_div_of_nonneg_left zero_le_two p1 le
  have b : 2 / (S + q) ^ 2 ≤ 2 / (1 + q) ^ 2 :=
    div_le_div_of_nonneg_left zero_le_two (by positivity) (pow_le_pow_left₀ p1.le le 2)
  unfold rate rate'
  refine ⟨by positivity, ?_, by positivity, ?_⟩
  · calc _ ≤ 1 / (1 + q) + 2 / (1 + q) := by linarith
      _ = _ := by ring
  · calc _ ≤ 1 / (1 + q) ^ 2 + 2 / (1 + q) ^ 2 := by linarith
      _ = _ := by ring

include hS in
/-- The Laplacian of the weight is small. -/
theorem laplace_le {q : ℝ} (hq : 0 ≤ q) : |2 * decay S q * (q * rate S q - 1)| ≤
    2 / Real.log S * (1 / (1 + q) ^ 2 + 2 * (S - 1) ^ 2 / (S + q) ^ 3) := by
  have l : 0 < Real.log S := Real.log_pos hS
  have p1 : 0 < 1 + q := by linarith
  have p2 : 0 < S + q := by linarith
  have k : (S - 1) ^ 2 ≤ (S + q) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  have a : decay S q * (1 / (1 + q)) ≤ 1 / Real.log S * (1 / (1 + q) ^ 2) := by
    refine (mul_le_mul_of_nonneg_right (decay_le hS hq) (by positivity)).trans_eq ?_
    field_simp
  have b : decay S q * (2 * q / (S + q)) ≤ 1 / Real.log S * (2 * (S - 1) ^ 2 / (S + q) ^ 3) := by
    have e : decay S q * (2 * q / (S + q)) =
        1 / Real.log S * (2 * (S - 1) ^ 2 / (S + q) ^ 3) * (q / (1 + q)) := by
      unfold decay; field_simp
    rw [e]
    exact mul_le_of_le_one_right (by positivity) ((div_le_one p1).mpr (by linarith))
  have a0 : 0 ≤ decay S q * (1 / (1 + q)) := mul_nonneg (decay_nonneg hS hq) (by positivity)
  have b0 : 0 ≤ decay S q * (2 * q / (S + q)) := mul_nonneg (decay_nonneg hS hq) (by positivity)
  have e : 2 * decay S q * (q * rate S q - 1) =
      2 * (decay S q * (2 * q / (S + q))) - 2 * (decay S q * (1 / (1 + q))) := by
    unfold rate; field_simp; ring
  rw [e, mul_add, abs_le]
  have r1 : 2 / Real.log S * (1 / (1 + q) ^ 2) = 2 * (1 / Real.log S * (1 / (1 + q) ^ 2)) := by ring
  have r2 : 2 / Real.log S * (2 * (S - 1) ^ 2 / (S + q) ^ 3) =
      2 * (1 / Real.log S * (2 * (S - 1) ^ 2 / (S + q) ^ 3)) := by ring
  rw [r1, r2]
  constructor <;> linarith

theorem continuousOn_of_deriv {f f' : ℝ → ℝ} (h : ∀ q, 0 ≤ q → HasDerivAt f (f' q) q) :
    ContinuousOn f (Ici 0) := fun q hq => (h q hq).continuousAt.continuousWithinAt

/-! ### Along a segment -/

/-- The error of Taylor's formula of order two for the weight. The step has squared length `e`
and inner product `b` with the point, whose squared length is `q`. -/
def gap (S q b e : ℝ) : ℝ := weight S (q - 2 * b + e) - weight S q - 2 * b * decay S q -
  2 * b ^ 2 * (decay S q * rate S q) + e * decay S q

/-- `1 / (1 + q) ^ (3 / 2)`. -/
def cubic (q : ℝ) : ℝ := 1 / ((1 + q) * √(1 + q))

section Segment
variable {q b e : ℝ}

/-- The squared length along the segment. -/
def path (q b e t : ℝ) : ℝ := q - 2 * b * t + e * t ^ 2

/-- Its derivative. -/
def path' (b e t : ℝ) : ℝ := 2 * e * t - 2 * b

theorem path_deriv (t : ℝ) : HasDerivAt (path q b e) (path' b e t) t := by
  have := (((hasDerivAt_id' t).const_mul (2 * b)).const_sub q).add
    ((hasDerivAt_pow 2 t).const_mul e)
  refine (this :).congr_deriv ?_
  unfold path'; push_cast; ring

theorem path'_deriv (t : ℝ) : HasDerivAt (path' b e) (2 * e) t :=
  (((hasDerivAt_id' t).const_mul (2 * e)).sub_const (2 * b) :).congr_deriv (by ring)

theorem path_continuous : Continuous (path q b e) := by unfold path; fun_prop

theorem path'_continuous : Continuous (path' b e) := by unfold path'; fun_prop

theorem path'_sq (cs : b ^ 2 ≤ q * e) (t : ℝ) : path' b e t ^ 2 ≤ 4 * e * path q b e t := by
  unfold path path'; nlinarith

/-- The second derivative of the weight along the segment. -/
def second (S q b e t : ℝ) : ℝ := decay S (path q b e t) *
  (rate S (path q b e t) * path' b e t ^ 2 - 2 * e)

/-- The third derivative. -/
def third (S q b e t : ℝ) : ℝ := decay S (path q b e t) *
  (6 * e * path' b e t * rate S (path q b e t) -
    (rate S (path q b e t) ^ 2 + rate' S (path q b e t)) * path' b e t ^ 3)

variable (hP : ∀ t, 0 ≤ path q b e t)

include hS hP in
theorem segment_one (t : ℝ) : HasDerivAt (fun t => weight S (path q b e t))
    (-decay S (path q b e t) * path' b e t) t := (weight_deriv hS (hP t)).comp t (path_deriv t)

include hS hP in
theorem segment_decay (t : ℝ) : HasDerivAt (fun t => decay S (path q b e t))
    (-(decay S (path q b e t) * rate S (path q b e t)) * path' b e t) t :=
  (decay_deriv hS (hP t)).comp t (path_deriv t)

include hS hP in
theorem segment_rate (t : ℝ) : HasDerivAt (fun t => rate S (path q b e t))
    (-rate' S (path q b e t) * path' b e t) t := (rate_deriv hS (hP t)).comp t (path_deriv t)

include hS hP in
theorem segment_two (t : ℝ) : HasDerivAt (fun t => -decay S (path q b e t) * path' b e t)
    (second S q b e t) t := by
  refine ((segment_decay hS hP t).neg.mul (path'_deriv t) :).congr_deriv ?_
  simp only [second, Pi.neg_apply]; ring

include hS hP in
theorem segment_three (t : ℝ) : HasDerivAt (second S q b e) (third S q b e t) t := by
  refine ((segment_decay hS hP t).mul
    (((segment_rate hS hP t).mul ((path'_deriv t).pow 2)).sub_const (2 * e)) :).congr_deriv ?_
  simp only [third, Pi.mul_apply, Pi.pow_apply]; push_cast; ring

include hS hP in
theorem segment_continuous : Continuous (fun t => decay S (path q b e t)) ∧
    Continuous (second S q b e) ∧ Continuous (third S q b e) ∧
    Continuous fun t => cubic (path q b e t) := by
  have cD : Continuous fun t => decay S (path q b e t) :=
    continuous_iff_continuousAt.mpr fun t => (segment_decay hS hP t).continuousAt
  have cR : Continuous fun t => rate S (path q b e t) :=
    continuous_iff_continuousAt.mpr fun t => (segment_rate hS hP t).continuousAt
  have c2 : Continuous (second S q b e) :=
    continuous_iff_continuousAt.mpr fun t => (segment_three hS hP t).continuousAt
  have cP := path_continuous (q := q) (b := b) (e := e)
  have cp := path'_continuous (b := b) (e := e)
  have o (t) : 0 < 1 + path q b e t := by linarith [hP t]
  have o' (t) : 0 < S + path q b e t := by linarith [hP t]
  have cR' : Continuous fun t => rate' S (path q b e t) :=
    (continuous_const.div ((continuous_const.add cP).pow 2) fun t => (pow_pos (o t) 2).ne').add
      (continuous_const.div ((continuous_const.add cP).pow 2) fun t => (pow_pos (o' t) 2).ne')
  refine ⟨cD, c2, ?_, ?_⟩
  · exact cD.mul (((continuous_const.mul cp).mul cR).sub (((cR.pow 2).add cR').mul (cp.pow 3)))
  · exact continuous_const.div ((continuous_const.add cP).mul (continuous_const.add cP).sqrt)
      fun t => (mul_pos (o t) (Real.sqrt_pos.mpr (o t))).ne'

include hS in
/-- The bound for the second derivative. -/
theorem second_bound {P p : ℝ} (e0 : 0 ≤ e) (P0 : 0 ≤ P) (pP : p ^ 2 ≤ 4 * e * P) :
    |decay S P * (rate S P * p ^ 2 - 2 * e)| ≤ 14 * e * decay S P := by
  have D0 := decay_nonneg hS P0
  obtain ⟨r0, r1, -, -⟩ := rate_bounds hS P0
  have h : 0 < 1 + P := by linarith
  have m : rate S P * p ^ 2 ≤ 12 * e := by
    calc _ ≤ 3 / (1 + P) * (4 * e * P) := mul_le_mul r1 pP (sq_nonneg _) (by positivity)
      _ = 12 * e * (P / (1 + P)) := by ring
      _ ≤ 12 * e := mul_le_of_le_one_right (by positivity) ((div_le_one h).mpr (by linarith))
  have m0 : 0 ≤ rate S P * p ^ 2 := mul_nonneg r0 (sq_nonneg _)
  rw [abs_mul, abs_of_nonneg D0, mul_comm]
  exact mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩) D0

include hS in
/-- The bound for the third derivative. -/
theorem third_bound {Q p : ℝ} (e0 : 0 ≤ e) (Q0 : 0 ≤ Q) (pQ : p ^ 2 ≤ 4 * e * Q) :
    |decay S Q * (6 * e * p * rate S Q - (rate S Q ^ 2 + rate' S Q) * p ^ 3)| ≤
      132 * (e * √e) / Real.log S * cubic Q := by
  have l : 0 < Real.log S := Real.log_pos hS
  have D0 := decay_nonneg hS Q0
  have D1 := decay_le hS Q0
  obtain ⟨r0, r1, r2, r3⟩ := rate_bounds hS Q0
  have h : 0 < 1 + Q := by linarith
  unfold cubic
  obtain ⟨r, rp, rr, hr⟩ : ∃ r : ℝ, 0 < r ∧ r ^ 2 = 1 + Q ∧ √(1 + Q) = r :=
    ⟨_, Real.sqrt_pos.mpr h, Real.sq_sqrt h.le, rfl⟩
  obtain ⟨w, w0, ww, hw⟩ : ∃ w : ℝ, 0 ≤ w ∧ w ^ 2 = e ∧ √e = w :=
    ⟨_, Real.sqrt_nonneg _, Real.sq_sqrt e0, rfl⟩
  rw [hr, hw]
  have pb : |p| ≤ 2 * w * r := by
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    calc p ^ 2 ≤ 4 * e * Q := pQ
      _ ≤ 4 * e * (1 + Q) := by nlinarith
      _ = (2 * w * r) ^ 2 := by rw [mul_pow, mul_pow, ww, rr]; ring
  have sum : rate S Q ^ 2 + rate' S Q ≤ 12 / r ^ 4 := by
    have : rate S Q ^ 2 ≤ (3 / (1 + Q)) ^ 2 := pow_le_pow_left₀ r0 r1 2
    calc _ ≤ (3 / (1 + Q)) ^ 2 + 3 / (1 + Q) ^ 2 := add_le_add this r3
      _ = 12 / (1 + Q) ^ 2 := by rw [div_pow]; ring
      _ = _ := by rw [← rr]; ring
  have t1 : (rate S Q ^ 2 + rate' S Q) * |p| ^ 3 ≤ 96 * w ^ 3 / r := by
    calc _ ≤ 12 / r ^ 4 * (2 * w * r) ^ 3 :=
          mul_le_mul sum (pow_le_pow_left₀ (abs_nonneg _) pb 3) (by positivity) (by positivity)
      _ = _ := by field_simp; ring
  have t2 : 6 * e * |p| * rate S Q ≤ 36 * w ^ 3 / r := by
    calc _ ≤ 6 * e * (2 * w * r) * (3 / (1 + Q)) := by gcongr
      _ = _ := by rw [← rr, ← ww]; field_simp; ring
  have split : |6 * e * p * rate S Q - (rate S Q ^ 2 + rate' S Q) * p ^ 3| ≤
      36 * w ^ 3 / r + 96 * w ^ 3 / r := by
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rwa [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 6 * e), abs_of_nonneg r0]
    · rwa [abs_mul, abs_of_nonneg (by positivity), abs_pow]
  rw [abs_mul, abs_of_nonneg D0]
  calc _ ≤ 1 / Real.log S * (1 / (1 + Q)) * (36 * w ^ 3 / r + 96 * w ^ 3 / r) :=
        mul_le_mul D1 split (abs_nonneg _) (by positivity)
    _ = _ := by rw [← ww]; field_simp; ring

theorem gap_eq : gap S q b e = weight S (path q b e 1) - weight S (path q b e 0) -
    -decay S (path q b e 0) * path' b e 0 - second S q b e 0 / 2 := by
  have h0 : path q b e 0 = q := by unfold path; ring
  have h1 : path q b e 1 = q - 2 * b + e := by unfold path; ring
  have h2 : path' b e 0 = -(2 * b) := by unfold path'; ring
  unfold gap second
  rw [h0, h1, h2]; ring

variable (e0 : 0 ≤ e) (cs : b ^ 2 ≤ q * e)

include hS e0 cs hP in
/-- **The first bound for the error** is quadratic in the step. -/
theorem gap_le : |gap S q b e| ≤
    (∫ t in (0 : ℝ)..1, 14 * e * decay S (path q b e t)) + 7 * e * decay S q := by
  obtain ⟨cD, c2, -, -⟩ := segment_continuous hS hP
  have b2 (t) : |second S q b e t| ≤ 14 * e * decay S (path q b e t) :=
    second_bound hS e0 (hP t) (path'_sq cs t)
  have k := taylor_two (segment_one hS hP) (segment_two hS hP) c2
  have k' : ∫ t in (0 : ℝ)..1, |second S q b e t| ≤
      ∫ t in (0 : ℝ)..1, 14 * e * decay S (path q b e t) :=
    intervalIntegral.integral_mono_on zero_le_one (c2.abs.intervalIntegrable 0 1)
      ((continuous_const.mul cD).intervalIntegrable 0 1) fun t _ => b2 t
  have z := b2 0
  rw [show path q b e 0 = q by unfold path; ring] at z
  rw [gap_eq]
  refine (abs_sub _ _).trans (add_le_add (k.trans k') ?_)
  rw [abs_div, abs_two]; linarith

include hS e0 cs hP in
/-- **The second bound for the error** is cubic, but tends to zero as `S` grows. -/
theorem gap_le' : |gap S q b e| ≤
    ∫ t in (0 : ℝ)..1, 132 * (e * √e) / Real.log S * cubic (path q b e t) := by
  obtain ⟨-, -, c3, cc⟩ := segment_continuous hS hP
  rw [gap_eq]
  refine (taylor_three (segment_one hS hP) (segment_two hS hP) (segment_three hS hP) c3).trans ?_
  exact intervalIntegral.integral_mono_on zero_le_one (c3.abs.intervalIntegrable 0 1)
    ((continuous_const.mul cc).intervalIntegrable 0 1) fun t _ =>
      third_bound hS e0 (hP t) (path'_sq cs t)

end Segment

/-! ### Radial integrals in the plane -/

section Radial
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- **Radial integrals in the plane.** The integral of `f (|L x| ^ 2)` is a constant times
`g 0`, for the antiderivative `- g` of `f` that vanishes at infinity. -/
theorem radial (L : E ≃L[ℝ] F) (dim : Module.finrank ℝ F = 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f g : ℝ → ℝ, (∀ q, 0 ≤ q → 0 ≤ f q) →
      (∀ q, 0 ≤ q → HasDerivAt g (-f q) q) → Tendsto g atTop (𝓝 0) →
        Integrable (fun x => f (‖L x‖ ^ 2)) μ ∧ ∫ x, f (‖L x‖ ^ 2) ∂μ = C * g 0 := by
  let ν := μ.map L
  have : ν.IsAddHaarMeasure := L.isAddHaarMeasure_map μ
  have : Nontrivial F := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  refine ⟨ν.real (Metric.ball 0 1), measureReal_nonneg, fun f g f0 hg lim => ?_⟩
  have d (r : ℝ) (hr : r ∈ Ici (0 : ℝ)) :
      HasDerivAt (fun r => g (r ^ 2) / 2) (-(r * f (r ^ 2))) r := by
    refine (((hg _ (sq_nonneg r)).comp r (hasDerivAt_pow 2 r)).div_const 2 :).congr_deriv ?_
    push_cast; ring
  have neg (r : ℝ) (hr : r ∈ Ioi (0 : ℝ)) : -(r * f (r ^ 2)) ≤ 0 :=
    neg_nonpos.mpr (mul_nonneg (le_of_lt hr) (f0 _ (sq_nonneg r)))
  have lim' : Tendsto (fun r : ℝ => g (r ^ 2) / 2) atTop (𝓝 0) := by
    simpa using (lim.comp (tendsto_pow_atTop two_ne_zero)).div_const 2
  have i1 := (integrableOn_Ioi_deriv_of_nonpos' d neg lim').neg
  have I1 := integral_Ioi_of_hasDerivAt_of_nonpos' d neg lim'
  have me : MeasurableEmbedding L := L.toHomeomorph.measurableEmbedding
  have i2 : Integrable (fun y : F => f (‖y‖ ^ 2)) ν := by
    refine (integrable_fun_norm_addHaar ν (f := fun r => f (r ^ 2))).mpr ?_
    rw [dim]
    refine i1.congr (.of_forall fun r => ?_)
    simp
  refine ⟨(me.integrable_map_iff).mp i2, ?_⟩
  have e : ∫ x, f (‖L x‖ ^ 2) ∂μ = ∫ y, f (‖y‖ ^ 2) ∂ν :=
    (me.integral_map fun y : F => f (‖y‖ ^ 2)).symm
  rw [e, integral_fun_norm_addHaar ν fun r => f (r ^ 2), dim]
  have : ∫ r in Ioi (0 : ℝ), r ^ (2 - 1) • f (r ^ 2) = g 0 / 2 := by
    rw [integral_neg] at I1
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at I1
    simpa using neg_eq_iff_eq_neg.mp I1
  rw [this]
  simp only [nsmul_eq_mul, smul_eq_mul]
  push_cast; ring

end Radial
end
end Energy
