/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Group.Measure

/-! # Subharmonic functions for random steps without symmetry

Let `ξ` be a random step in a group with an invariant measure. Suppose that a function `h`
with values in `[0, 1]` is at most its average `E h (ξ + x)`. Then for every integrable
weight `φ ≥ 0` (`mean_energy`)

`∫ φ x * E (h (ξ + x) - h x) ^ 2 ≤ ∫ |E φ (x - ξ) - φ x|`.

No symmetry of `ξ` is used. If there are weights that tend to one while the right side tends
to zero, then `h` does not change along the steps (`invariant_of_weights`).

On the line such weights exist for **every** step with a finite mean equal to zero. They are
the triangles `tri R x = max 0 (1 - |x| / R)` with `R` tending to infinity
(`triangle_change`). A second moment is not needed.
-/

open MeasureTheory Filter Topology Metric
open scoped ENNReal

namespace Energy
noncomputable section

section General
variable {α E : Type*} [MeasurableSpace α] {m : Measure α} [IsProbabilityMeasure m]
  [AddCommGroup E] [MeasurableSpace E] [MeasurableAdd₂ E] [MeasurableNeg E] {π : Measure E}
  [SFinite π] [π.IsAddLeftInvariant] {ξ : α → E} (mξ : Measurable ξ)

/-- Add the step to the point. -/
def shear (ξ : α → E) (p : α × E) : α × E := (p.1, ξ p.1 + p.2)

omit [IsProbabilityMeasure m] [MeasurableNeg E] in
include mξ in
theorem shear_preserving [SFinite m] :
    MeasurePreserving (shear ξ) (m.prod π) (m.prod π) :=
  (MeasurePreserving.id m).skew_product (g := fun a x => ξ a + x)
    ((mξ.comp measurable_fst).add measurable_snd)
    (.of_forall fun a => (measurePreserving_add_left π (ξ a)).map_eq)

variable {h : E → ℝ} (mh : Measurable h) (h0 : ∀ x, 0 ≤ h x) (h1 : ∀ x, h x ≤ 1)
  (sub : ∀ᵐ x ∂π, h x ≤ ∫ a, h (ξ a + x) ∂m)

include mξ mh h0 h1 sub in
/-- **The energy bound without symmetry.** -/
theorem mean_energy {φ : E → ℝ} (mφ : Measurable φ) (iφ : Integrable φ π) (φ0 : ∀ x, 0 ≤ φ x) :
    Integrable (fun p : α × E => φ p.2 * (h (ξ p.1 + p.2) - h p.2) ^ 2) (m.prod π) ∧
    ∫ p, φ p.2 * (h (ξ p.1 + p.2) - h p.2) ^ 2 ∂m.prod π ≤
      ∫ x, |∫ a, φ (-ξ a + x) ∂m - φ x| ∂π := by
  have sh := shear_preserving (m := m) (π := π) mξ
  have mn : Measurable fun p : α × E => ξ p.1 + p.2 := (mξ.comp measurable_fst).add measurable_snd
  have mb : Measurable fun p : α × E => -ξ p.1 + p.2 :=
    (mξ.comp measurable_fst).neg.add measurable_snd
  have i2 : Integrable (fun p : α × E => φ p.2) (m.prod π) := iφ.comp_snd m
  have bdd {f : α × E → ℝ} (mf : Measurable f) (f1 : ∀ p, |f p| ≤ 1) :
      Integrable (fun p : α × E => φ p.2 * f p) (m.prod π) :=
    i2.mono' ((mφ.comp measurable_snd).mul mf).aestronglyMeasurable (.of_forall fun p => by
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (φ0 _)]
      exact mul_le_of_le_one_right (φ0 _) (f1 p))
  have pr {s t : ℝ} (s0 : 0 ≤ s) (s1 : s ≤ 1) (t0 : 0 ≤ t) (t1 : t ≤ 1) : |s * t| ≤ 1 := by
    rw [abs_of_nonneg (mul_nonneg s0 t0)]; exact (mul_le_of_le_one_right s0 t1).trans s1
  let A (p : α × E) := φ p.2 * (h (ξ p.1 + p.2) * h (ξ p.1 + p.2))
  let A' (p : α × E) := φ (-ξ p.1 + p.2) * (h p.2 * h p.2)
  let B (p : α × E) := φ p.2 * (h p.2 * h (ξ p.1 + p.2))
  let D (p : α × E) := φ p.2 * (h p.2 * h p.2)
  have m2 : Measurable fun p : α × E => h p.2 := mh.comp measurable_snd
  have m3 : Measurable fun p : α × E => h (ξ p.1 + p.2) := mh.comp mn
  have iA : Integrable A (m.prod π) := bdd (m3.mul m3) fun p => pr (h0 _) (h1 _) (h0 _) (h1 _)
  have iB : Integrable B (m.prod π) := bdd (m2.mul m3) fun p => pr (h0 _) (h1 _) (h0 _) (h1 _)
  have iD : Integrable D (m.prod π) := bdd (m2.mul m2) fun p => pr (h0 _) (h1 _) (h0 _) (h1 _)
  have mA' : Measurable A' := (mφ.comp mb).mul (m2.mul m2)
  have eA : A = A' ∘ shear ξ := by
    funext p; simp only [A, A', shear, Function.comp_apply, neg_add_cancel_left]
  have iA' : Integrable A' (m.prod π) :=
    (sh.integrable_comp mA'.aestronglyMeasurable).mp (eA ▸ iA)
  have IA : ∫ p, A p ∂m.prod π = ∫ p, A' p ∂m.prod π := by
    conv_rhs => rw [← sh.map_eq]
    rw [integral_map sh.measurable.aemeasurable mA'.aestronglyMeasurable, eA]
    rfl
  have i4 : Integrable (fun p : α × E => φ (-ξ p.1 + p.2)) (m.prod π) := by
    refine (sh.integrable_comp (mφ.comp mb).aestronglyMeasurable).mp ?_
    have : (fun p : α × E => φ (-ξ p.1 + p.2)) ∘ shear ξ = fun p => φ p.2 := by
      funext p; simp only [shear, Function.comp_apply, neg_add_cancel_left]
    rwa [show (φ ∘ fun p : α × E => -ξ p.1 + p.2) ∘ shear ξ = fun p => φ p.2 from this]
  let ψ (x : E) := ∫ a, φ (-ξ a + x) ∂m - φ x
  have iψ : Integrable ψ π := i4.integral_prod_right.sub iφ
  -- integrate the samples first
  have JA : ∫ p, A' p ∂m.prod π = ∫ x, (∫ a, φ (-ξ a + x) ∂m) * (h x * h x) ∂π := by
    rw [integral_prod_symm _ iA']
    refine integral_congr_ae (.of_forall fun x => ?_)
    change ∫ a, φ (-ξ a + x) * (h x * h x) ∂m = _
    exact integral_mul_const _ _
  have JB : ∫ p, B p ∂m.prod π = ∫ x, φ x * (h x * ∫ a, h (ξ a + x) ∂m) ∂π := by
    rw [integral_prod_symm _ iB]
    refine integral_congr_ae (.of_forall fun x => ?_)
    change ∫ a, φ x * (h x * h (ξ a + x)) ∂m = _
    rw [integral_const_mul, integral_const_mul]
  have JD : ∫ p, D p ∂m.prod π = ∫ x, φ x * (h x * h x) ∂π := by
    rw [integral_prod_symm _ iD]
    refine integral_congr_ae (.of_forall fun x => ?_)
    change ∫ _a, φ x * (h x * h x) ∂m = _
    rw [integral_const, probReal_univ, one_smul]
  have kD : Integrable (fun x => φ x * (h x * h x)) π := by
    refine iφ.mono' (mφ.mul (mh.mul mh)).aestronglyMeasurable (.of_forall fun x => ?_)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (φ0 _)]
    exact mul_le_of_le_one_right (φ0 _) (pr (h0 _) (h1 _) (h0 _) (h1 _))
  have kB : Integrable (fun x => φ x * (h x * ∫ a, h (ξ a + x) ∂m)) π := by
    refine iB.integral_prod_right.congr (.of_forall fun x => ?_)
    change ∫ a, φ x * (h x * h (ξ a + x)) ∂m = _
    rw [integral_const_mul, integral_const_mul]
  have kA : Integrable (fun x => (∫ a, φ (-ξ a + x) ∂m) * (h x * h x)) π := by
    refine iA'.integral_prod_right.congr (.of_forall fun x => ?_)
    change ∫ a, φ (-ξ a + x) * (h x * h x) ∂m = _
    exact integral_mul_const _ _
  have DB : ∫ p, D p ∂m.prod π ≤ ∫ p, B p ∂m.prod π := by
    rw [JB, JD]
    exact integral_mono_ae kD kB (sub.mono fun x hx =>
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hx (h0 x)) (φ0 x))
  have form (p : α × E) : φ p.2 * (h (ξ p.1 + p.2) - h p.2) ^ 2 = A p - 2 * B p + D p := by
    simp only [A, B, D]; ring
  have iAB : Integrable (fun p => A p - 2 * B p) (m.prod π) := iA.sub (iB.const_mul 2)
  simp only [form]
  refine ⟨iAB.add iD, ?_⟩
  rw [integral_add iAB iD, integral_sub iA (iB.const_mul 2), integral_const_mul]
  have last : ∫ p, A p ∂m.prod π - ∫ p, D p ∂m.prod π ≤ ∫ x, |ψ x| ∂π := by
    rw [IA, JA, JD, ← integral_sub kA kD]
    refine integral_mono (kA.sub kD) iψ.abs fun x => ?_
    have e : (∫ a, φ (-ξ a + x) ∂m) * (h x * h x) - φ x * (h x * h x) = ψ x * (h x * h x) := by
      simp only [ψ]; ring
    change (∫ a, φ (-ξ a + x) ∂m) * (h x * h x) - φ x * (h x * h x) ≤ |ψ x|
    rw [e]
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (pr (h0 _) (h1 _) (h0 _) (h1 _))
  linarith

include mξ mh h0 h1 sub in
/-- **Weights of vanishing change.** -/
theorem invariant_of_weights {φ : ℕ → E → ℝ} (mφ : ∀ n, Measurable (φ n))
    (iφ : ∀ n, Integrable (φ n) π) (φ0 : ∀ n x, 0 ≤ φ n x)
    (one : ∀ x, Tendsto (fun n => φ n x) atTop (𝓝 1))
    (small : Tendsto (fun n => ∫ x, |∫ a, φ n (-ξ a + x) ∂m - φ n x| ∂π) atTop (𝓝 0)) :
    ∀ᵐ p ∂m.prod π, h (ξ p.1 + p.2) = h p.2 := by
  let f (n : ℕ) (p : α × E) : ℝ := φ n p.2 * (h (ξ p.1 + p.2) - h p.2) ^ 2
  have key (n) := mean_energy mξ mh h0 h1 sub (mφ n) (iφ n) (φ0 n)
  have f0 (n p) : 0 ≤ f n p := mul_nonneg (φ0 _ _) (sq_nonneg _)
  have mg : Measurable fun p : α × E => (h (ξ p.1 + p.2) - h p.2) ^ 2 :=
    ((mh.comp ((mξ.comp measurable_fst).add measurable_snd)).sub
      (mh.comp measurable_snd)).pow_const 2
  have mf (n) : Measurable (f n) := ((mφ n).comp measurable_snd).mul mg
  have lim : Tendsto (fun n => ∫ p, f n p ∂m.prod π) atTop (𝓝 0) :=
    squeeze_zero (fun n => integral_nonneg (f0 n)) (fun n => (key n).2) small
  have zero : ∫⁻ p, ENNReal.ofReal ((h (ξ p.1 + p.2) - h p.2) ^ 2) ∂m.prod π = 0 := by
    have pt (p : α × E) : liminf (fun n => ENNReal.ofReal (f n p)) atTop =
        ENNReal.ofReal ((h (ξ p.1 + p.2) - h p.2) ^ 2) := by
      refine Tendsto.liminf_eq (ENNReal.tendsto_ofReal ?_)
      simpa using (one p.2).mul_const ((h (ξ p.1 + p.2) - h p.2) ^ 2)
    have fatou := lintegral_liminf_le (μ := m.prod π) (u := atTop)
      (f := fun n p => ENNReal.ofReal (f n p)) fun n => (mf n).ennreal_ofReal
    simp only [pt] at fatou
    refine le_zero_iff.mp (fatou.trans_eq (Tendsto.liminf_eq ?_))
    have e (n) : ∫⁻ p, ENNReal.ofReal (f n p) ∂m.prod π = ENNReal.ofReal (∫ p, f n p ∂m.prod π) :=
      (ofReal_integral_eq_lintegral_ofReal (key n).1 (.of_forall (f0 n))).symm
    simp only [e]
    simpa using ENNReal.tendsto_ofReal lim
  refine ((lintegral_eq_zero_iff mg.ennreal_ofReal).mp zero).mono fun p hp => ?_
  have k : (h (ξ p.1 + p.2) - h p.2) ^ 2 ≤ 0 := ENNReal.ofReal_eq_zero.mp hp
  exact sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm k (sq_nonneg _)))

end General

/-! ### Triangles on the line -/

/-- The triangle of height one over `[-R, R]`. -/
def tri (R x : ℝ) : ℝ := max 0 (1 - |x| / R)

/-- Its slope. -/
def slope (R x : ℝ) : ℝ := if R ≤ |x| then 0 else if 0 ≤ x then -1 / R else 1 / R

/-- The error of the linear approximation. -/
def defect (R v x : ℝ) : ℝ := tri R (-v + x) - tri R x + v * slope R x

variable {R : ℝ} (hR : 0 < R)

theorem tri_nonneg (x : ℝ) : 0 ≤ tri R x := le_max_left _ _

theorem tri_continuous (R : ℝ) : Continuous (tri R) := by unfold tri; fun_prop

theorem slope_measurable (R : ℝ) : Measurable (slope R) := by
  refine Measurable.ite (measurableSet_le measurable_const continuous_abs.measurable)
    measurable_const (Measurable.ite measurableSet_Ici measurable_const measurable_const)

theorem defect_measurable (R : ℝ) : Measurable fun p : ℝ × ℝ => defect R p.1 p.2 :=
  (((tri_continuous R).measurable.comp (measurable_fst.neg.add measurable_snd)).sub
    ((tri_continuous R).measurable.comp measurable_snd)).add
    (measurable_fst.mul ((slope_measurable R).comp measurable_snd))

include hR in
theorem tri_le_one (x : ℝ) : tri R x ≤ 1 :=
  max_le zero_le_one (sub_le_self _ (by positivity))

include hR in
theorem tri_far {x : ℝ} (h : R ≤ |x|) : tri R x = 0 :=
  max_eq_left (sub_nonpos.mpr ((one_le_div hR).mpr h))

include hR in
theorem tri_near {x : ℝ} (h : |x| ≤ R) : tri R x = 1 - |x| / R :=
  max_eq_right (sub_nonneg.mpr ((div_le_one hR).mpr h))

include hR in
theorem tri_change (x y : ℝ) : |tri R y - tri R x| ≤ |y - x| / R := by
  have h1 := abs_max_sub_max_le_max (0 : ℝ) (1 - |y| / R) 0 (1 - |x| / R)
  rw [sub_self, abs_zero] at h1
  refine (h1.trans (max_le (abs_nonneg _) le_rfl) : |tri R y - tri R x| ≤ _).trans ?_
  have : 1 - |y| / R - (1 - |x| / R) = (|x| - |y|) / R := by ring
  rw [this, abs_div, abs_of_pos hR, abs_sub_comm y x]
  exact div_le_div_of_nonneg_right (abs_abs_sub_abs_le _ _) hR.le

include hR in
theorem slope_le (x : ℝ) : |slope R x| ≤ 1 / R := by
  unfold slope
  split
  · rw [abs_zero]; positivity
  · split
    · rw [neg_div, abs_neg, abs_of_pos (by positivity)]
    · rw [abs_of_pos (by positivity)]

include hR in
theorem defect_le (v x : ℝ) : |defect R v x| ≤ 2 * |v| / R := by
  have a := tri_change hR x (-v + x)
  rw [add_sub_cancel_right, abs_neg] at a
  have b : |v * slope R x| ≤ |v| * (1 / R) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (slope_le hR x) (abs_nonneg _)
  calc _ ≤ _ := abs_add_le _ _
    _ ≤ |v| / R + |v| * (1 / R) := add_le_add a b
    _ = _ := by ring

include hR in
/-- Away from the three corners the linear approximation is exact. -/
theorem defect_zero {v x : ℝ} (h0 : |v| < |x|) (h1 : |v| < |x - R|) (h2 : |v| < |x + R|) :
    defect R v x = 0 := by
  obtain ⟨l, u⟩ := abs_le.mp (le_refl |v|)
  unfold defect slope
  rcases lt_abs.mp h0 with a | a
  · rcases lt_abs.mp h1 with b | b
    · have x1 : R ≤ |x| := (by linarith [abs_nonneg v] : R ≤ x).trans (le_abs_self _)
      have x2 : R ≤ |-v + x| := (by linarith : R ≤ -v + x).trans (le_abs_self _)
      rw [tri_far hR x1, tri_far hR x2, ite_eq_left x1]; ring
    · have p : 0 ≤ x := by linarith [abs_nonneg v]
      have q : 0 ≤ -v + x := by linarith
      have x1 : |x| < R := by rw [abs_of_nonneg p]; linarith [abs_nonneg v]
      have x2 : |-v + x| ≤ R := by rw [abs_of_nonneg q]; linarith
      rw [tri_near hR x1.le, tri_near hR x2, ite_eq_right (not_le.mpr x1), ite_eq_left p,
        abs_of_nonneg p, abs_of_nonneg q]
      field_simp; ring
  · rcases lt_abs.mp h2 with b | b
    · have p : x < 0 := by linarith [abs_nonneg v]
      have q : -v + x ≤ 0 := by linarith
      have x1 : |x| < R := by rw [abs_of_neg p]; linarith [abs_nonneg v]
      have x2 : |-v + x| ≤ R := by rw [abs_of_nonpos q]; linarith
      rw [tri_near hR x1.le, tri_near hR x2, ite_eq_right (not_le.mpr x1),
        ite_eq_right (not_le.mpr p), abs_of_neg p, abs_of_nonpos q]
      field_simp; ring
    · have x1 : R ≤ |x| := (by linarith [abs_nonneg v] : R ≤ -x).trans (neg_le_abs _)
      have x2 : R ≤ |-v + x| := (by linarith : R ≤ -(-v + x)).trans (neg_le_abs _)
      rw [tri_far hR x1, tri_far hR x2, ite_eq_left x1]; ring

include hR in
/-- The error is small for large triangles. -/
theorem lintegral_defect (v : ℝ) :
    ∫⁻ x, ENNReal.ofReal |defect R v x| ≤ ENNReal.ofReal (12 * v ^ 2 / R) := by
  let K : Set ℝ := closedBall 0 |v| ∪ closedBall R |v| ∪ closedBall (-R) |v|
  have mK : MeasurableSet K := (measurableSet_closedBall.union measurableSet_closedBall).union
    measurableSet_closedBall
  have volK : volume K ≤ ENNReal.ofReal (6 * |v|) := by
    refine (measure_union_le _ _).trans ((add_le_add_left (measure_union_le _ _) _).trans_eq ?_)
    rw [Real.volume_closedBall, Real.volume_closedBall, Real.volume_closedBall,
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1; ring
  calc ∫⁻ x, ENNReal.ofReal |defect R v x|
      ≤ ∫⁻ x, K.indicator (fun _ => ENNReal.ofReal (2 * |v| / R)) x := by
        refine lintegral_mono fun x => ?_
        by_cases hx : x ∈ K
        · rw [Set.indicator_of_mem hx]
          exact ENNReal.ofReal_le_ofReal (defect_le hR v x)
        · have : x ∉ closedBall (0 : ℝ) |v| ∧ x ∉ closedBall R |v| ∧ x ∉ closedBall (-R) |v| :=
            ⟨fun h => hx (.inl (.inl h)), fun h => hx (.inl (.inr h)), fun h => hx (.inr h)⟩
          simp only [mem_closedBall, not_le, Real.dist_eq, sub_zero, sub_neg_eq_add] at this
          rw [defect_zero hR this.1 this.2.1 this.2.2, abs_zero, ENNReal.ofReal_zero]
          exact zero_le
    _ = ENNReal.ofReal (2 * |v| / R) * volume K := lintegral_indicator_const mK _
    _ ≤ ENNReal.ofReal (2 * |v| / R) * ENNReal.ofReal (6 * |v|) := mul_le_mul_right volK _
    _ = ENNReal.ofReal (12 * v ^ 2 / R) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← sq_abs v]; congr 1; ring

include hR in
/-- The error is at most a multiple of the step, whatever the size of the triangle. -/
theorem lintegral_defect' (v : ℝ) :
    ∫⁻ x, ENNReal.ofReal |defect R v x| ≤ ENNReal.ofReal (12 * |v|) := by
  rcases le_total |v| R with le | le
  · refine (lintegral_defect hR v).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [div_le_iff₀ hR, ← sq_abs v]
    nlinarith [mul_le_mul_of_nonneg_left le (abs_nonneg v)]
  · have one : ∀ c : ℝ, ∫⁻ x, (closedBall c R).indicator (fun _ => (1 : ℝ≥0∞)) x =
        ENNReal.ofReal (2 * R) := fun c => by
      rw [lintegral_indicator_const measurableSet_closedBall, one_mul, Real.volume_closedBall]
    have bound (x : ℝ) : ENNReal.ofReal |defect R v x| ≤
        (closedBall v R).indicator (fun _ => (1 : ℝ≥0∞)) x +
          ENNReal.ofReal (1 + |v| / R) * (closedBall 0 R).indicator (fun _ => (1 : ℝ≥0∞)) x := by
      have t (y : ℝ) (c : ℝ) (e : |y| = |x - c|) : ENNReal.ofReal (tri R y) ≤
          (closedBall c R).indicator (fun _ => (1 : ℝ≥0∞)) x := by
        by_cases hx : x ∈ closedBall c R
        · rw [Set.indicator_of_mem hx]; exact ENNReal.ofReal_le_one.mpr (tri_le_one hR y)
        · rw [mem_closedBall, Real.dist_eq, ← e, not_le] at hx
          rw [tri_far hR hx.le, ENNReal.ofReal_zero]; exact zero_le
      have s : |defect R v x| ≤ tri R (-v + x) + (tri R x + |v| * |slope R x|) := by
        unfold defect
        have := abs_mul v (slope R x)
        have a := abs_le.mp (le_refl |v * slope R x|)
        rw [abs_le]
        constructor <;> linarith [tri_nonneg (R := R) x, tri_nonneg (R := R) (-v + x), a.1, a.2]
      refine (ENNReal.ofReal_le_ofReal s).trans ?_
      rw [ENNReal.ofReal_add (tri_nonneg _)
        (add_nonneg (tri_nonneg _) (mul_nonneg (abs_nonneg _) (abs_nonneg _)))]
      refine add_le_add (t _ v (by congr 1; ring)) ?_
      by_cases hx : x ∈ closedBall (0 : ℝ) R
      · rw [Set.indicator_of_mem hx, mul_one]
        refine ENNReal.ofReal_le_ofReal (add_le_add (tri_le_one hR x) ?_)
        exact (mul_le_mul_of_nonneg_left (slope_le hR x) (abs_nonneg _)).trans_eq (by ring)
      · rw [mem_closedBall, Real.dist_eq, sub_zero, not_le] at hx
        rw [tri_far hR hx.le, slope, ite_eq_left hx.le, abs_zero, mul_zero, add_zero,
          ENNReal.ofReal_zero]
        exact zero_le
    refine (lintegral_mono bound).trans ?_
    rw [lintegral_add_left (measurable_const.indicator measurableSet_closedBall),
      lintegral_const_mul _ (measurable_const.indicator measurableSet_closedBall), one, one,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have : 2 * R + (1 + |v| / R) * (2 * R) = 4 * R + 2 * |v| := by field_simp; ring
    linarith

include hR in
theorem tri_integrable : Integrable (tri R) := by
  refine (tri_continuous R).integrable_of_hasCompactSupport
    (HasCompactSupport.intro (isCompact_closedBall 0 R) fun x hx => ?_)
  rw [mem_closedBall, Real.dist_eq, sub_zero, not_le] at hx
  exact tri_far hR hx.le

theorem tri_tendsto (x : ℝ) : Tendsto (fun n : ℕ => tri (n + 1) x) atTop (𝓝 1) := by
  have k : Tendsto (fun n : ℕ => 1 - |x| * (1 / ((n : ℝ) + 1))) atTop (𝓝 1) := by
    simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul |x| |>.const_sub 1
  have := (tendsto_const_nhds (x := (0 : ℝ))).max k
  rw [max_eq_right zero_le_one] at this
  refine this.congr fun n => ?_
  unfold tri
  rw [mul_one_div]

section Mean
variable {α : Type*} [MeasurableSpace α] {m : Measure α} [IsProbabilityMeasure m] {ξ : α → ℝ}
  (mξ : Measurable ξ) (iξ : Integrable ξ m) (mean : ∫ a, ξ a ∂m = 0)

include mξ iξ mean in
/-- **Triangles change little on average** along a step with mean zero. -/
theorem triangle_change : Tendsto (fun n : ℕ =>
    ∫ x, |∫ a, tri (n + 1) (-ξ a + x) ∂m - tri (n + 1) x|) atTop (𝓝 0) := by
  have pos (n : ℕ) : (0 : ℝ) < n + 1 := by positivity
  have mdef (n : ℕ) : Measurable fun p : ℝ × α => ENNReal.ofReal |defect (n + 1) (ξ p.2) p.1| :=
    (continuous_abs.measurable.comp ((defect_measurable (n + 1)).comp
      ((mξ.comp measurable_snd).prodMk measurable_fst))).ennreal_ofReal
  let e (n : ℕ) (a : α) : ℝ≥0∞ := ∫⁻ x, ENNReal.ofReal |defect (n + 1) (ξ a) x|
  have lim : Tendsto (fun n => ∫⁻ a, e n a ∂m) atTop (𝓝 0) := by
    have k := tendsto_lintegral_of_dominated_convergence (μ := m) (F := e) (f := fun _ => 0)
      (fun a => ENNReal.ofReal (12 * |ξ a|)) (fun n => (mdef n).lintegral_prod_left')
      (fun n => .of_forall fun a => lintegral_defect' (pos n) (ξ a))
      (Integrable.lintegral_lt_top (iξ.abs.const_mul 12)).ne (.of_forall fun a => ?_)
    · rwa [lintegral_zero] at k
    · have l : Tendsto (fun n : ℕ => ENNReal.ofReal (12 * ξ a ^ 2 * (1 / ((n : ℝ) + 1)))) atTop
          (𝓝 0) := by
        simpa using ENNReal.tendsto_ofReal
          ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (12 * ξ a ^ 2))
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds l (fun _ => zero_le)
        fun n => (lintegral_defect (pos n) (ξ a)).trans_eq ?_
      rw [mul_one_div]
  have bound (n : ℕ) : ∫⁻ x, ENNReal.ofReal |∫ a, tri (n + 1) (-ξ a + x) ∂m - tri (n + 1) x| ≤
      ∫⁻ a, e n a ∂m := by
    rw [show ∫⁻ a, e n a ∂m = ∫⁻ x, ∫⁻ a, ENNReal.ofReal |defect (n + 1) (ξ a) x| ∂m from
      (lintegral_lintegral_swap (mdef n).aemeasurable).symm]
    refine lintegral_mono fun x => ?_
    have i1 : Integrable (fun a => tri (n + 1) (-ξ a + x)) m := by
      refine (integrable_const (1 : ℝ)).mono'
        ((tri_continuous _).measurable.comp (mξ.neg.add_const x)).aestronglyMeasurable
        (.of_forall fun a => ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (tri_nonneg _)]
      exact tri_le_one (pos n) _
    have eq : ∫ a, tri (n + 1) (-ξ a + x) ∂m - tri (n + 1) x = ∫ a, defect (n + 1) (ξ a) x ∂m := by
      have i2 : Integrable (fun a => tri (n + 1) (-ξ a + x) - tri (n + 1) x) m :=
        i1.sub (integrable_const _)
      unfold defect
      rw [integral_add i2 (iξ.mul_const _), integral_sub i1 (integrable_const _), integral_const,
        probReal_univ, one_smul, integral_mul_const, mean, zero_mul, add_zero]
    rw [eq]
    simp only [← Real.eNorm_eq_ofReal_abs]
    exact eNorm_integral_le_lintegral_eNorm _
  have k := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim (fun _ => zero_le) bound)
  refine k.congr fun n => ?_
  have m1 : Measurable fun x => |∫ a, tri (n + 1) (-ξ a + x) ∂m - tri (n + 1) x| := by
    have j : Measurable fun p : ℝ × α => tri (n + 1) (-ξ p.2 + p.1) :=
      (tri_continuous _).measurable.comp ((mξ.comp measurable_snd).neg.add measurable_fst)
    exact continuous_abs.measurable.comp
      ((j.stronglyMeasurable.integral_prod_right').measurable.sub (tri_continuous _).measurable)
  exact (integral_eq_lintegral_of_nonneg_ae (.of_forall fun _ => abs_nonneg _)
    m1.aestronglyMeasurable).symm

end Mean
end
end Energy
