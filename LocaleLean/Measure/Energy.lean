/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-! # Subharmonic functions and cutoffs of small energy

Let finitely many invertible maps `T i` preserve a measure. Suppose that a function
`h` with values in `[0, 1]` is at most the average of its values at the points `T i x` and
`(T i)⁻¹ x`. Test this inequality with a square integrable function `χ`. It bounds the
change of `h` along the maps, weighted by `χ ^ 2`, by the change of `χ`
(`energy_bound`):

`∑ i, ∫ χ ^ 2 * (h ∘ T i - h) ^ 2 ≤ 8 * ∑ i, ∫ (χ ∘ T i - χ) ^ 2`.

So if some functions `χ` tend to one and the right side tends to zero, then `h` does not
change along the maps at all (`invariant_of_cutoffs`).
-/

open MeasureTheory Filter Topology

namespace Energy
variable {X I : Type*} [MeasurableSpace X] {π : Measure X} [Fintype I] {T : I → X ≃ᵐ X}

/-- The pointwise inequality behind `energy_bound`. -/
theorem pointwise {a b u w : ℝ} (u0 : 0 ≤ u) (u1 : u ≤ 1) (w0 : 0 ≤ w) (w1 : w ≤ 1) :
    a ^ 2 * u * w + b ^ 2 * w * u - a ^ 2 * u ^ 2 - b ^ 2 * w ^ 2 ≤
      2 * (b - a) ^ 2 - 1 / 4 * (a ^ 2 * (w - u) ^ 2) := by
  have k1 := sq_nonneg (4 * (b - a) + (a + b) * (w + u) * (w - u) / 2)
  have k2 : (w + u) ^ 2 ≤ 4 := by nlinarith
  have k3 := mul_le_mul_of_nonneg_left k2 (sq_nonneg ((a + b) * (w - u)))
  have k4 := mul_nonneg (sq_nonneg (a - b)) (sq_nonneg (w - u))
  have k5 := mul_nonneg (sq_nonneg b) (sq_nonneg (w - u))
  linarith

variable (hT : ∀ i, MeasurePreserving (T i) π π) {h : X → ℝ} (mh : Measurable h)
  (h0 : ∀ x, 0 ≤ h x) (h1 : ∀ x, h x ≤ 1)
  (sub : ∀ᵐ x ∂π, 2 * Fintype.card I * h x ≤ ∑ i, (h (T i x) + h ((T i).symm x)))

include hT mh h0 h1 sub in
/-- **The energy bound.** -/
theorem energy_bound {χ : X → ℝ} (mχ : Measurable χ) (iχ : Integrable (fun x => χ x ^ 2) π) :
    ∑ i, ∫ x, χ x ^ 2 * (h (T i x) - h x) ^ 2 ∂π ≤
      8 * ∑ i, ∫ x, (χ (T i x) - χ x) ^ 2 ∂π := by
  -- products of `χ ^ 2` with bounded functions are integrable
  have bdd {f : X → ℝ} (mf : Measurable f) (f0 : ∀ x, |f x| ≤ 1) :
      Integrable (fun x => χ x ^ 2 * f x) π :=
    iχ.mono' ((mχ.pow_const 2).mul mf).aestronglyMeasurable (.of_forall fun x => by
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg (χ x))]
      exact mul_le_of_le_one_right (sq_nonneg _) (f0 x))
  have mhT (i) : Measurable fun x => h (T i x) := mh.comp (T i).measurable
  have mhS (i) : Measurable fun x => h ((T i).symm x) := mh.comp (T i).symm.measurable
  have a1 {s t : ℝ} (s0 : 0 ≤ s) (s1 : s ≤ 1) (t0 : 0 ≤ t) (t1 : t ≤ 1) : |s * t| ≤ 1 := by
    rw [abs_of_nonneg (mul_nonneg s0 t0)]; exact (mul_le_of_le_one_right s0 t1).trans s1
  let F (i : I) (x : X) := χ x ^ 2 * (h x * h (T i x))
  let G (x : X) := χ x ^ 2 * (h x * h x)
  let S (i : I) (x : X) := χ x ^ 2 * (h x * h ((T i).symm x))
  have iF (i) : Integrable (F i) π := bdd (mh.mul (mhT i)) fun x => a1 (h0 _) (h1 _) (h0 _) (h1 _)
  have iG : Integrable G π := bdd (mh.mul mh) fun x => a1 (h0 _) (h1 _) (h0 _) (h1 _)
  have iS (i) : Integrable (S i) π := bdd (mh.mul (mhS i)) fun x =>
    a1 (h0 _) (h1 _) (h0 _) (h1 _)
  have iGT (i) : Integrable (fun x => G (T i x)) π := (hT i).integrable_comp_of_integrable iG
  have iST (i) : Integrable (fun x => S i (T i x)) π :=
    (hT i).integrable_comp_of_integrable (iS i)
  have iχT (i) : Integrable (fun x => χ (T i x) ^ 2) π := (hT i).integrable_comp_of_integrable iχ
  have iD (i) : Integrable (fun x => (χ (T i x) - χ x) ^ 2) π := by
    refine (((iχT i).add iχ).const_mul 2).mono'
      (((mχ.comp (T i).measurable).sub mχ).pow_const 2).aestronglyMeasurable
      (.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    simp only [Pi.add_apply]
    nlinarith [sq_nonneg (χ (T i x) + χ x)]
  have iE (i) : Integrable (fun x => χ x ^ 2 * (h (T i x) - h x) ^ 2) π :=
    bdd (((mhT i).sub mh).pow_const 2) fun x => by
      rw [abs_of_nonneg (sq_nonneg _), sq_le_one_iff_abs_le_one, abs_le]
      constructor <;> linarith [h0 x, h1 x, h0 (T i x), h1 (T i x)]
  -- the test
  have test : 0 ≤ ∑ i, (∫ x, F i x ∂π + ∫ x, S i x ∂π - 2 * ∫ x, G x ∂π) := by
    have e : ∑ i, (∫ x, F i x ∂π + ∫ x, S i x ∂π - 2 * ∫ x, G x ∂π) =
        ∫ x, ∑ i, (F i x + S i x - 2 * G x) ∂π := by
      have iH (i) : Integrable (fun x => F i x + S i x - 2 * G x) π :=
        ((iF i).add (iS i)).sub (iG.const_mul 2)
      rw [integral_finsetSum _ fun i _ => iH i]
      refine Finset.sum_congr rfl fun i _ => ?_
      have i2 : Integrable (fun x => F i x + S i x) π := (iF i).add (iS i)
      rw [integral_sub i2 (iG.const_mul 2), integral_add (iF i) (iS i), integral_const_mul]
    rw [e]
    refine integral_nonneg_of_ae (sub.mono fun x hx => ?_)
    have : ∑ i, (F i x + S i x - 2 * G x) = χ x ^ 2 * h x *
        (∑ i, (h (T i x) + h ((T i).symm x)) - 2 * Fintype.card I * h x) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_sub,
        Finset.mul_sum]
      congr 1
      · exact Finset.sum_congr rfl fun i _ => by simp only [F, S]; ring
      · simp only [G]; ring
    change 0 ≤ ∑ i, (F i x + S i x - 2 * G x)
    rw [this]
    exact mul_nonneg (mul_nonneg (sq_nonneg _) (h0 x)) (sub_nonneg.mpr hx)
  have each (i) : ∫ x, F i x ∂π + ∫ x, S i x ∂π - 2 * ∫ x, G x ∂π ≤
      2 * ∫ x, (χ (T i x) - χ x) ^ 2 ∂π -
        1 / 4 * ∫ x, χ x ^ 2 * (h (T i x) - h x) ^ 2 ∂π := by
    have eS : ∫ x, S i x ∂π = ∫ x, S i (T i x) ∂π := ((hT i).integral_comp' (S i)).symm
    have eG : ∫ x, G x ∂π = ∫ x, G (T i x) ∂π := ((hT i).integral_comp' G).symm
    calc _ = ∫ x, (F i x + S i (T i x) - G x - G (T i x)) ∂π := by
          have i2 : Integrable (fun x => F i x + S i (T i x)) π := (iF i).add (iST i)
          have i3 : Integrable (fun x => F i x + S i (T i x) - G x) π := i2.sub iG
          rw [integral_sub i3 (iGT i), integral_sub i2 iG, integral_add (iF i) (iST i),
            ← eS, ← eG]
          ring
      _ ≤ ∫ x, (2 * (χ (T i x) - χ x) ^ 2 - 1 / 4 * (χ x ^ 2 * (h (T i x) - h x) ^ 2)) ∂π := by
          refine integral_mono ((((iF i).add (iST i)).sub iG).sub (iGT i))
            (((iD i).const_mul 2).sub ((iE i).const_mul (1 / 4))) fun x => ?_
          refine le_trans (le_of_eq ?_)
            (pointwise (a := χ x) (b := χ (T i x)) (h0 x) (h1 x) (h0 (T i x)) (h1 (T i x)))
          simp only [F, S, G, MeasurableEquiv.symm_apply_apply]
          ring
      _ = _ := by
          rw [integral_sub ((iD i).const_mul 2) ((iE i).const_mul (1 / 4)), integral_const_mul,
            integral_const_mul]
  have total := test.trans (Finset.sum_le_sum fun i _ => each i)
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at total
  linarith

include hT mh h0 h1 sub in
/-- **Cutoffs of vanishing energy.** If some functions tend to one and their change along
the maps tends to zero, then `h` does not change along the maps. -/
theorem invariant_of_cutoffs {χ : ℕ → X → ℝ} (mχ : ∀ n, Measurable (χ n))
    (iχ : ∀ n, Integrable (fun x => χ n x ^ 2) π)
    (one : ∀ x, Tendsto (fun n => χ n x) atTop (𝓝 1))
    (small : ∀ i, Tendsto (fun n => ∫ x, (χ n (T i x) - χ n x) ^ 2 ∂π) atTop (𝓝 0)) (i : I) :
    ∀ᵐ x ∂π, h (T i x) = h x := by
  let f (n : ℕ) (x : X) : ℝ := χ n x ^ 2 * (h (T i x) - h x) ^ 2
  have f0 (n x) : 0 ≤ f n x := mul_nonneg (sq_nonneg _) (sq_nonneg _)
  have mf (n) : Measurable (f n) :=
    ((mχ n).pow_const 2).mul (((mh.comp (T i).measurable).sub mh).pow_const 2)
  have if' (n) : Integrable (f n) π := (iχ n).mono' (mf n).aestronglyMeasurable
    (.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (f0 n x)]
      refine mul_le_of_le_one_right (sq_nonneg _) ?_
      rw [sq_le_one_iff_abs_le_one, abs_le]
      constructor <;> linarith [h0 x, h1 x, h0 (T i x), h1 (T i x)])
  have lim : Tendsto (fun n => ∫ x, f n x ∂π) atTop (𝓝 0) := by
    have k : Tendsto (fun n => 8 * ∑ j, ∫ x, (χ n (T j x) - χ n x) ^ 2 ∂π) atTop (𝓝 0) := by
      simpa using (tendsto_finsetSum Finset.univ fun j _ => small j).const_mul 8
    refine squeeze_zero (fun n => integral_nonneg (f0 n)) (fun n => ?_) k
    refine le_trans ?_ (energy_bound hT mh h0 h1 sub (mχ n) (iχ n))
    exact Finset.single_le_sum
      (f := fun j => ∫ x, χ n x ^ 2 * (h (T j x) - h x) ^ 2 ∂π)
      (fun j _ => integral_nonneg fun x => mul_nonneg (sq_nonneg _) (sq_nonneg _))
      (Finset.mem_univ i)
  have zero : ∫⁻ x, ENNReal.ofReal ((h (T i x) - h x) ^ 2) ∂π = 0 := by
    have pt (x) : liminf (fun n => ENNReal.ofReal (f n x)) atTop =
        ENNReal.ofReal ((h (T i x) - h x) ^ 2) := by
      refine Tendsto.liminf_eq (ENNReal.tendsto_ofReal ?_)
      simpa using ((one x).pow 2).mul_const ((h (T i x) - h x) ^ 2)
    have fatou := lintegral_liminf_le (μ := π) (u := atTop)
      (f := fun n x => ENNReal.ofReal (f n x)) fun n => (mf n).ennreal_ofReal
    simp only [pt] at fatou
    refine le_zero_iff.mp (fatou.trans_eq ?_)
    refine Tendsto.liminf_eq ?_
    have e (n) : ∫⁻ x, ENNReal.ofReal (f n x) ∂π = ENNReal.ofReal (∫ x, f n x ∂π) :=
      (ofReal_integral_eq_lintegral_ofReal (if' n) (.of_forall (f0 n))).symm
    simp only [e]
    simpa using ENNReal.tendsto_ofReal lim
  have m2 : Measurable fun x => ENNReal.ofReal ((h (T i x) - h x) ^ 2) :=
    (((mh.comp (T i).measurable).sub mh).pow_const 2).ennreal_ofReal
  refine ((lintegral_eq_zero_iff m2).mp zero).mono fun x hx => ?_
  have k : (h (T i x) - h x) ^ 2 ≤ 0 := ENNReal.ofReal_eq_zero.mp hx
  exact sub_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm k (sq_nonneg _)))

end Energy
