/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Measure.Energy
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric

/-! # Cutoffs on spaces of at most quadratic growth

Let `X` be a metric space with a measure for which the ball of radius `r ≥ 1` around some
point has measure at most `C * r ^ 2`. Then there are functions of bounded support that
tend to one, and whose change along any measure preserving map of bounded displacement
tends to zero in mean square (`cutoff_energy`).

The function `tent k` is one up to distance `2 ^ k`, and zero from distance `2 ^ (k + 1)`
on. One tent changes by a bounded amount in mean square. Different tents change in
different places, so the average of the first `n` tents changes by at most a constant
times `1 / n`.
-/

open MeasureTheory Filter Topology Metric

namespace Energy
noncomputable section
variable {X : Type*} [PseudoMetricSpace X] (o : X)

/-- One up to distance `2 ^ k`, zero from distance `2 ^ (k + 1)` on. -/
def tent (k : ℕ) (x : X) : ℝ := max 0 (min 1 (2 - dist x o / 2 ^ k))

theorem tent_nonneg (k : ℕ) (x : X) : 0 ≤ tent o k x := le_max_left _ _

theorem tent_le_one (k : ℕ) (x : X) : tent o k x ≤ 1 := max_le zero_le_one (min_le_left _ _)

theorem tent_continuous (k : ℕ) : Continuous (tent o k) := by unfold tent; fun_prop

theorem tent_far {k : ℕ} {x : X} (h : 2 * 2 ^ k ≤ dist x o) : tent o k x = 0 := by
  refine max_eq_left ((min_le_right _ _).trans ?_)
  rwa [sub_nonpos, le_div_iff₀ (by positivity)]

theorem tent_near {k : ℕ} {x : X} (h : dist x o ≤ 2 ^ k) : tent o k x = 1 := by
  have : dist x o / 2 ^ k ≤ 1 := (div_le_one (by positivity)).mpr h
  unfold tent
  rw [min_eq_left (by linarith), max_eq_right zero_le_one]

theorem tent_tendsto (x : X) : Tendsto (fun k => tent o k x) atTop (𝓝 1) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt (one_lt_two (α := ℝ))).eventually_ge_atTop
    (dist x o)] with k hk
  exact (tent_near o hk).symm

theorem tent_change (k : ℕ) (x y : X) : |tent o k y - tent o k x| ≤ dist y x / 2 ^ k := by
  have h1 := abs_max_sub_max_le_max (0 : ℝ) (min 1 (2 - dist y o / 2 ^ k)) 0
    (min 1 (2 - dist x o / 2 ^ k))
  have h2 := abs_min_sub_min_le_max (1 : ℝ) (2 - dist y o / 2 ^ k) 1 (2 - dist x o / 2 ^ k)
  rw [sub_self, abs_zero] at h1 h2
  replace h1 := h1.trans (max_le (abs_nonneg _) le_rfl)
  replace h2 := h2.trans (max_le (abs_nonneg _) le_rfl)
  refine (h1 : |tent o k y - tent o k x| ≤ _).trans (h2.trans ?_)
  have : 2 - dist y o / 2 ^ k - (2 - dist x o / 2 ^ k) = (dist x o - dist y o) / 2 ^ k := by ring
  rw [this, abs_div, abs_of_pos (show (0 : ℝ) < 2 ^ k by positivity), dist_comm y x]
  exact div_le_div_of_nonneg_right (abs_dist_sub_le _ _ _) (by positivity)

/-- The average of the first `n` tents. -/
def cutoff (n : ℕ) (x : X) : ℝ := (n : ℝ)⁻¹ * ∑ k ∈ Finset.range n, tent o k x

theorem cutoff_tendsto (x : X) : Tendsto (fun n => cutoff o n x) atTop (𝓝 1) :=
  (tent_tendsto o x).cesaro

theorem cutoff_nonneg (n : ℕ) (x : X) : 0 ≤ cutoff o n x :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => tent_nonneg o _ x)

theorem cutoff_le_one (n : ℕ) (x : X) : cutoff o n x ≤ 1 := by
  have h : ∑ k ∈ Finset.range n, tent o k x ≤ n := by
    simpa using Finset.sum_le_sum fun k (_ : k ∈ Finset.range n) => tent_le_one o k x
  unfold cutoff
  rcases n.eq_zero_or_pos with rfl | pos
  · simp
  · rw [inv_mul_le_iff₀ (by positivity), mul_one]
    exact h

variable [MeasurableSpace X] [BorelSpace X]

theorem cutoff_measurable (n : ℕ) : Measurable (cutoff o n) :=
  (Finset.measurable_sum _ fun k _ => (tent_continuous o k).measurable).const_mul _

variable {π : Measure X} {C : ℝ} (C0 : 0 ≤ C)
  (vol : ∀ r, 1 ≤ r → π (closedBall o r) ≤ ENNReal.ofReal (C * r ^ 2))

include C0 vol in
/-- The integral of a function that is bounded and vanishes outside a ball. -/
theorem integral_le_of_ball {f : X → ℝ} (mf : Measurable f) {B r : ℝ} (B0 : 0 ≤ B) (hr : 1 ≤ r)
    (hf : ∀ x, |f x| ≤ B) (far : ∀ x, r < dist x o → f x = 0) :
    Integrable f π ∧ ∫ x, |f x| ∂π ≤ B * (C * r ^ 2) := by
  have fin : π (closedBall o r) < ⊤ := (vol r hr).trans_lt ENNReal.ofReal_lt_top
  have ig : Integrable ((closedBall o r).indicator fun _ => B) π :=
    (integrable_indicator_iff isClosed_closedBall.measurableSet).mpr
      (integrableOn_const fin.ne)
  have le (x) : |f x| ≤ (closedBall o r).indicator (fun _ => B) x := by
    by_cases h : x ∈ closedBall o r
    · rw [Set.indicator_of_mem h]; exact hf x
    · rw [Set.indicator_of_notMem h, far x (not_le.mp h), abs_zero]
  have i : Integrable f π := ig.mono' mf.aestronglyMeasurable (.of_forall le)
  refine ⟨i, (integral_mono i.abs ig le).trans ?_⟩
  rw [integral_indicator_const _ isClosed_closedBall.measurableSet, smul_eq_mul, mul_comm]
  refine mul_le_mul_of_nonneg_left ?_ B0
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) (vol r hr)

include C0 vol in
theorem cutoff_integrable (n : ℕ) : Integrable (fun x => cutoff o n x ^ 2) π := by
  have i : Integrable (cutoff o n) π := by
    suffices each : ∀ k : ℕ, Integrable (tent o k) π by
      exact (integrable_finsetSum (Finset.range n) fun k _ => each k).const_mul (n : ℝ)⁻¹
    intro k
    refine (integral_le_of_ball (f := tent o k) o C0 vol (tent_continuous o k).measurable
      zero_le_one (r := 2 * 2 ^ k) ?_ (fun x => ?_) fun x h => tent_far o h.le).1
    · have : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ one_le_two
      linarith
    · rw [abs_of_nonneg (tent_nonneg o k x)]; exact tent_le_one o k x
  refine i.mono' ((cutoff_measurable o n).pow_const 2).aestronglyMeasurable (.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), sq]
  exact mul_le_of_le_one_right (cutoff_nonneg o n x) (cutoff_le_one o n x)

include C0 vol in
/-- **The cutoffs have vanishing energy** along a map of bounded displacement. -/
theorem cutoff_energy {T : X → X} (mT : Measurable T) {R : ℝ} (hR : ∀ x, dist (T x) x ≤ R) :
    Tendsto (fun n => ∫ x, (cutoff o n (T x) - cutoff o n x) ^ 2 ∂π) atTop (𝓝 0) := by
  have R0 : 0 ≤ R := dist_nonneg.trans (hR o)
  let D (k : ℕ) (x : X) : ℝ := tent o k (T x) - tent o k x
  let W := 2 + R
  let A := R * (C * W ^ 2)
  have A0 : 0 ≤ A := by positivity
  have mD (k) : Measurable (D k) :=
    ((tent_continuous o k).measurable.comp mT).sub (tent_continuous o k).measurable
  have D1 (k x) : |D k x| ≤ R / 2 ^ k := (tent_change o k x (T x)).trans
    (div_le_div_of_nonneg_right (hR x) (by positivity))
  have base (k) := integral_le_of_ball o C0 vol (mD k) (B := R / 2 ^ k) (r := W * 2 ^ k)
    (by positivity) (by nlinarith [one_le_pow₀ (one_le_two (α := ℝ)) (n := k)]) (D1 k)
    fun x hx => by
      have p : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ one_le_two
      have q : R ≤ R * 2 ^ k := le_mul_of_one_le_right R0 p
      have e : W * 2 ^ k = 2 * 2 ^ k + R * 2 ^ k := by ring
      have t : dist x o ≤ R + dist (T x) o := by
        have := dist_triangle x (T x) o
        rw [dist_comm x (T x)] at this
        linarith [hR x]
      simp only [D]
      rw [tent_far o (show 2 * 2 ^ k ≤ dist (T x) o by linarith),
        tent_far o (show 2 * 2 ^ k ≤ dist x o by linarith), sub_self]
  have iD (k) := (base k).1
  have ID (k) : ∫ x, |D k x| ∂π ≤ A * 2 ^ k := (base k).2.trans_eq (by
    simp only [A]; field_simp)
  let s (n : ℕ) (x : X) : ℝ := ∑ k ∈ Finset.range n, D k x
  have ms (n) : Measurable (s n) := Finset.measurable_sum _ fun k _ => mD k
  have is (n) : Integrable (s n) π := integrable_finsetSum _ fun k _ => iD k
  have Is (n) : ∫ x, |s n x| ∂π ≤ A * 2 ^ n := by
    induction n with
    | zero => simpa [s] using A0
    | succ n ih =>
      calc ∫ x, |s (n + 1) x| ∂π ≤ ∫ x, (|s n x| + |D n x|) ∂π :=
            integral_mono (is _).abs ((is n).abs.add (iD n).abs) fun x => by
              simp only [s, Finset.sum_range_succ]; exact abs_add_le _ _
        _ = ∫ x, |s n x| ∂π + ∫ x, |D n x| ∂π := integral_add (is n).abs (iD n).abs
        _ ≤ A * 2 ^ n + A * 2 ^ n := add_le_add ih (ID n)
        _ = A * 2 ^ (n + 1) := by ring
  -- multiplying by the change of one more tent
  have mul {f : X → ℝ} (mf : Measurable f) (jf : Integrable f π) (n : ℕ)
      (If : ∫ x, |f x| ∂π ≤ A * 2 ^ n) :
      Integrable (fun x => f x * D n x) π ∧ ∫ x, f x * D n x ∂π ≤ R * A := by
    have le (x) : |f x * D n x| ≤ R / 2 ^ n * |f x| := by
      rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right (D1 n x) (abs_nonneg _)
    have i : Integrable (fun x => f x * D n x) π :=
      (jf.abs.const_mul _).mono' (mf.mul (mD n)).aestronglyMeasurable (.of_forall le)
    refine ⟨i, ?_⟩
    calc ∫ x, f x * D n x ∂π ≤ ∫ x, R / 2 ^ n * |f x| ∂π :=
          integral_mono i (jf.abs.const_mul _) fun x => (le_abs_self _).trans (le x)
      _ = R / 2 ^ n * ∫ x, |f x| ∂π := integral_const_mul _ _
      _ ≤ R / 2 ^ n * (A * 2 ^ n) := mul_le_mul_of_nonneg_left If (by positivity)
      _ = R * A := by field_simp
  have sq (n) : Integrable (fun x => s n x ^ 2) π ∧ ∫ x, s n x ^ 2 ∂π ≤ 3 * (R * A) * n := by
    induction n with
    | zero => simp [s]
    | succ n ih =>
      obtain ⟨i1, h1⟩ := mul (ms n) (is n) n (Is n)
      obtain ⟨i2, h2⟩ := mul (mD n) (iD n) n (ID n)
      have e (x) : s (n + 1) x ^ 2 = s n x ^ 2 + 2 * (s n x * D n x) + D n x * D n x := by
        simp only [s, Finset.sum_range_succ]; ring
      simp only [e]
      have i3 : Integrable (fun x => s n x ^ 2 + 2 * (s n x * D n x)) π :=
        ih.1.add (i1.const_mul 2)
      refine ⟨i3.add i2, ?_⟩
      rw [integral_add i3 i2, integral_add ih.1 (i1.const_mul 2), integral_const_mul]
      push_cast
      linarith [ih.2]
  have form (n : ℕ) (x : X) : (cutoff o n (T x) - cutoff o n x) ^ 2 =
      ((n : ℝ)⁻¹) ^ 2 * s n x ^ 2 := by
    simp only [cutoff, s, D, Finset.sum_sub_distrib]; ring
  simp only [form, integral_const_mul]
  have lim : Tendsto (fun n : ℕ => 3 * (R * A) * (n : ℝ)⁻¹) atTop (𝓝 0) := by
    simpa using tendsto_inv_atTop_nhds_zero_nat.const_mul (3 * (R * A))
  refine squeeze_zero (fun n => mul_nonneg (sq_nonneg _)
    (integral_nonneg fun x => sq_nonneg _)) (fun n => ?_) lim
  refine (mul_le_mul_of_nonneg_left (sq n).2 (sq_nonneg _)).trans_eq ?_
  rcases n.eq_zero_or_pos with rfl | pos
  · simp
  · field_simp

end
end Energy
