/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.PolyaExit

/-! # The simple random walk

At each step go to one of the `2 d` nearest neighbours in `ℤ ^ d`, each with the
same chance. Pólya's theorem says that this walk is recurrent exactly when
`d ≤ 2` (`simple_polya`). The same then holds for the exit condition, and for the
zero-one law and minimality on the space without points
(`simple_exits_iff`, `simple_zero_one_iff`, `simple_minimal_iff`).

From dimension three on, the function `1 - (|x| ^ 2 + 24) ^ (-1 / 4)` is bounded,
grows on average, and is not constant (`escape_grows`). That is the whole proof
that the walk is not recurrent. No return probability is computed. In
dimensions one and two the walk is one of the coin walks treated before.
-/

open TopologicalSpace MeasureTheory SigmaValuation SigmaSublocale SigmaCompleteLattice
open scoped ENNReal

namespace MarkovChain.Polya
noncomputable section

/-- All neighbours are equally likely. -/
def neighbours (d : ℕ) : Measure (Fin d × Bool) := (2 * d : ℝ≥0∞)⁻¹ • Measure.count

theorem lintegral_neighbours (d : ℕ) (f : Fin d × Bool → ℝ≥0∞) :
    ∫⁻ a, f a ∂neighbours d = (2 * d : ℝ≥0∞)⁻¹ * ∑ i, (f (i, true) + f (i, false)) := by
  rw [neighbours, lintegral_smul_measure, lintegral_count, tsum_fintype, smul_eq_mul,
    Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]

instance (d : ℕ) [NeZero d] : IsProbabilityMeasure (neighbours d) := ⟨by
  have k := lintegral_neighbours d fun _ => 1
  rw [lintegral_one] at k
  rw [k, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, one_add_one_eq_two,
    mul_comm (d : ℝ≥0∞)]
  exact ENNReal.inv_mul_cancel (mul_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr (NeZero.ne d)))
    (by finiteness)⟩

/-- Go to a neighbour. -/
def simple {d : ℕ} (a : Fin d × Bool) (x : Fin d → ℤ) : Fin d → ℤ :=
  x + Pi.single a.1 (if a.2 then 1 else -1)

theorem measurable_simple {d : ℕ} (x : Fin d → ℤ) : Measurable fun a => simple a x := .of_discrete

theorem simple_continuous {d : ℕ} (x : Fin d → ℤ) : Continuous fun a => simple a x :=
  continuous_of_discreteTopology

/-! ### Dimension three and above -/

/-- The square of the distance to the origin. -/
def sq {d : ℕ} (x : Fin d → ℤ) : ℝ := ∑ i, (x i : ℝ) ^ 2

theorem sq_nonneg' {d : ℕ} (x : Fin d → ℤ) : 0 ≤ sq x := Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem sq_simple {d : ℕ} (x : Fin d → ℤ) (i : Fin d) (b : Bool) :
    sq (simple (i, b) x) = sq x + 1 + 2 * (if b then 1 else -1) * x i := by
  classical
  have e (j) : ((simple (i, b) x j : ℤ) : ℝ) ^ 2 =
      (x j : ℝ) ^ 2 + if j = i then 1 + 2 * (if b then 1 else -1) * (x i : ℝ) else 0 := by
    unfold simple
    by_cases h : j = i
    · subst h
      cases b <;> simp <;> ring
    · simp [h]
  unfold sq
  simp only [e, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

/-- `r ^ (-1 / 4)`. -/
def root (r : ℝ) : ℝ := r⁻¹ ^ (1 / 4 : ℝ)

theorem root_nonneg {r : ℝ} (h : 0 ≤ r) : 0 ≤ root r := Real.rpow_nonneg (inv_nonneg.mpr h) _

theorem root_le {r q : ℝ} (hr : 0 < r) (hq : 0 ≤ q) (h : 1 ≤ q ^ 4 * r) : root r ≤ q := by
  have e : (q ^ 4) ^ (1 / 4 : ℝ) = q := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hq]; norm_num
  rw [← e]
  refine Real.rpow_le_rpow (inv_nonneg.mpr hr.le) ?_ (by norm_num)
  rwa [inv_le_iff_one_le_mul₀ hr]

theorem le_root {r q : ℝ} (hr : 0 < r) (hq : 0 ≤ q) (h : q ^ 4 * r ≤ 1) : q ≤ root r := by
  have e : (q ^ 4) ^ (1 / 4 : ℝ) = q := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hq]; norm_num
  conv_lhs => rw [← e]
  refine Real.rpow_le_rpow (by positivity) ?_ (by norm_num)
  rwa [inv_eq_one_div, le_div_iff₀ hr]

theorem root_mul {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) : root (r * s) = root r * root s := by
  unfold root
  rw [mul_inv, Real.mul_rpow (inv_nonneg.mpr hr) (inv_nonneg.mpr hs)]

theorem root_near {y : ℝ} (h : |y| ≤ 1 / 5) : root (1 + y) ≤ 1 - y / 4 + 3 / 16 * y ^ 2 := by
  obtain ⟨a, b⟩ := abs_le.mp h
  refine root_le (by linarith) (by nlinarith [sq_nonneg y]) ?_
  have e : (1 - y / 4 + 3 / 16 * y ^ 2) ^ 4 * (1 + y) - 1 = y ^ 2 * (1 / 8 + y / 2 +
      y ^ 2 * (-69 / 256 + 61 / 256 * y + y ^ 2 * (-159 / 2048 + 135 / 4096 * y +
        y ^ 2 * (-351 / 65536 + 81 / 65536 * y)))) := by ring
  have y2 : y ^ 2 ≤ 1 / 25 := by nlinarith
  have y0 := sq_nonneg y
  have c1 : -1 / 100 ≤ -351 / 65536 + 81 / 65536 * y := by linarith
  have d1 : -1 / 100 ≤ y ^ 2 * (-351 / 65536 + 81 / 65536 * y) := by nlinarith
  have c2 : -1 / 10 ≤ -159 / 2048 + 135 / 4096 * y +
      y ^ 2 * (-351 / 65536 + 81 / 65536 * y) := by linarith
  have d2 : -1 / 100 ≤ y ^ 2 * (-159 / 2048 + 135 / 4096 * y +
      y ^ 2 * (-351 / 65536 + 81 / 65536 * y)) := by nlinarith
  have c3 : -1 / 3 ≤ -69 / 256 + 61 / 256 * y + y ^ 2 * (-159 / 2048 + 135 / 4096 * y +
      y ^ 2 * (-351 / 65536 + 81 / 65536 * y)) := by linarith
  have d3 : -1 / 60 ≤ y ^ 2 * (-69 / 256 + 61 / 256 * y + y ^ 2 * (-159 / 2048 + 135 / 4096 * y +
      y ^ 2 * (-351 / 65536 + 81 / 65536 * y))) := by nlinarith
  have := mul_nonneg y0 (show 0 ≤ 1 / 8 + y / 2 + y ^ 2 * (-69 / 256 + 61 / 256 * y +
    y ^ 2 * (-159 / 2048 + 135 / 4096 * y + y ^ 2 * (-351 / 65536 + 81 / 65536 * y)))
    by linarith)
  linarith

/-- The function `(|x| ^ 2 + 24) ^ (-1 / 4)` shrinks on average from dimension three on. -/
theorem root_shrinks {d : ℕ} (hd : 3 ≤ d) (x : Fin d → ℤ) :
    ∑ i, (root (sq (simple (i, true) x) + 24) + root (sq (simple (i, false) x) + 24)) ≤
      2 * d * root (sq x + 24) := by
  have q0 := sq_nonneg' x
  let s := sq x + 25
  have hs : 0 < s := by positivity
  have w0 : 0 ≤ root s := root_nonneg hs.le
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have pair (i) : root (sq (simple (i, true) x) + 24) + root (sq (simple (i, false) x) + 24) ≤
      root s * (2 + 3 / 2 * (x i : ℝ) ^ 2 / s ^ 2) := by
    let y := 2 * (x i : ℝ) / s
    have small : |y| ≤ 1 / 5 := by
      have one : (x i : ℝ) ^ 2 ≤ sq x :=
        Finset.single_le_sum (f := fun i => (x i : ℝ) ^ 2) (fun _ _ => sq_nonneg _)
          (Finset.mem_univ i)
      rw [abs_div, abs_of_pos hs, div_le_iff₀ hs, abs_le]
      constructor <;> nlinarith [sq_nonneg ((x i : ℝ) - 5), sq_nonneg ((x i : ℝ) + 5)]
    have e1 : sq (simple (i, true) x) + 24 = s * (1 + y) := by
      rw [sq_simple, mul_add, mul_one, mul_div_cancel₀ _ hs.ne']; simp [s]; ring
    have e2 : sq (simple (i, false) x) + 24 = s * (1 + -y) := by
      rw [sq_simple, mul_add, mul_one, mul_neg, mul_div_cancel₀ _ hs.ne']; simp [s]; ring
    obtain ⟨l, u⟩ := abs_le.mp small
    rw [e1, e2, root_mul hs.le (by linarith), root_mul hs.le (by linarith), ← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ w0
    have a := root_near small
    have b := root_near ((abs_neg y).trans_le small)
    have e : 3 / 2 * (x i : ℝ) ^ 2 / s ^ 2 = 3 / 8 * y ^ 2 := by
      simp only [y, div_pow]; ring
    rw [e]
    linarith
  refine (Finset.sum_le_sum fun i _ => pair i).trans ?_
  have total : ∑ i, root s * (2 + 3 / 2 * (x i : ℝ) ^ 2 / s ^ 2) =
      root s * (2 * d + 3 / 2 * sq x / s ^ 2) := by
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← Finset.sum_div, ← Finset.mul_sum, mul_comm (d : ℝ)]
    rfl
  rw [total]
  have z0 : 0 < 1 / s := by positivity
  have z1 : 1 / s ≤ 1 / 25 := one_div_le_one_div_of_le (by norm_num) (by simp only [s]; linarith)
  have grow : 1 + 1 / s / 4 ≤ root (1 - 1 / s) := by
    refine le_root (by linarith) (by positivity) ?_
    generalize 1 / s = z at z0 z1
    nlinarith [pow_pos z0 2, pow_pos z0 3, pow_pos z0 4, pow_pos z0 5]
  have e : sq x + 24 = s * (1 - 1 / s) := by
    rw [mul_sub, mul_one, mul_one_div_cancel hs.ne']; simp only [s]; ring
  rw [e, root_mul hs.le (by linarith), mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ w0
  have h : 3 / 2 * sq x / s ^ 2 ≤ 2 * d * (1 / s / 4) := by
    rw [div_le_iff₀ (by positivity)]
    have : 2 * (d : ℝ) * (1 / s / 4) * s ^ 2 = d * s / 2 := by field_simp; ring
    rw [this]
    have : 3 * s ≤ d * s := mul_le_mul_of_nonneg_right hd' hs.le
    have : sq x ≤ s := by simp only [s]; linarith
    linarith
  have := mul_le_mul_of_nonneg_left grow (show (0 : ℝ) ≤ 2 * d by positivity)
  linarith

theorem root_le_one {d : ℕ} (x : Fin d → ℤ) : root (sq x + 24) ≤ 1 :=
  root_le (by linarith [sq_nonneg' x]) zero_le_one (by linarith [sq_nonneg' x])

/-- **A bounded function that grows on average** in dimension three and above. -/
theorem escape_grows {d : ℕ} (hd : 3 ≤ d) (x : Fin d → ℤ) :
    ENNReal.ofReal (1 - root (sq x + 24)) ≤
      ∫⁻ a, ENNReal.ofReal (1 - root (sq (simple a x) + 24)) ∂neighbours d := by
  have d0 : 0 < d := by omega
  have hd' : (0 : ℝ) < 2 * d := by positivity
  have c : (2 * d : ℝ≥0∞) = ENNReal.ofReal (2 * d) := by
    rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat]
  have p (a : Fin d × Bool) : 0 ≤ 1 - root (sq (simple a x) + 24) :=
    sub_nonneg.mpr (root_le_one _)
  have e (i) : ENNReal.ofReal (1 - root (sq (simple (i, true) x) + 24)) +
      ENNReal.ofReal (1 - root (sq (simple (i, false) x) + 24)) =
      ENNReal.ofReal ((1 - root (sq (simple (i, true) x) + 24)) +
        (1 - root (sq (simple (i, false) x) + 24))) := (ENNReal.ofReal_add (p _) (p _)).symm
  rw [lintegral_neighbours]
  simp only [e]
  rw [← ENNReal.ofReal_sum_of_nonneg fun i _ => add_nonneg (p _) (p _), c,
    ← ENNReal.ofReal_inv_of_pos hd', ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [le_inv_mul_iff₀ hd']
  have k := root_shrinks hd x
  have : ∑ i, ((1 - root (sq (simple (i, true) x) + 24)) +
      (1 - root (sq (simple (i, false) x) + 24))) = 2 * d -
      ∑ i, (root (sq (simple (i, true) x) + 24) + root (sq (simple (i, false) x) + 24)) := by
    rw [eq_sub_iff_add_eq, ← Finset.sum_add_distrib]
    calc _ = ∑ _i : Fin d, (2 : ℝ) := Finset.sum_congr rfl fun i _ => by ring
      _ = 2 * d := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                        mul_comm]
  rw [this]
  linarith

theorem not_liouville {d : ℕ} (hd : 3 ≤ d) : ¬ Liouville (neighbours d) simple := by
  intro lio
  let o : Fin d := ⟨0, by omega⟩
  have k := lio (fun x => ENNReal.ofReal (1 - root (sq x + 24)))
    (fun x => ENNReal.ofReal_le_one.mpr
      (sub_le_self _ (root_nonneg (by linarith [sq_nonneg' x])))) (escape_grows hd)
    0 (simple (o, true) 0)
  have z : sq (0 : Fin d → ℤ) = 0 := by simp [sq]
  rw [sq_simple, z] at k
  have p (r : ℝ) (h : 1 ≤ r) : 0 ≤ 1 - root r :=
    sub_nonneg.mpr (root_le (by linarith) zero_le_one (by linarith))
  rw [ENNReal.ofReal_eq_ofReal_iff (p _ (by norm_num)) (p _ (by simp))] at k
  have lt : root (0 + 1 + 2 * (if true = true then 1 else -1) * (((0 : Fin d → ℤ) o : ℤ) : ℝ) +
      24) <
      root (0 + 24) := by
    refine Real.rpow_lt_rpow (by simp; norm_num) ?_ (by norm_num)
    simp
    norm_num
  linarith

/-! ### Dimensions one and two -/

theorem liouville_one : Liouville (neighbours 1) simple := by
  intro h h1 sub
  have lio := (trivial_iff_liouville (coins 1) measurable_walk).mp
    ((trivial_iff_visits (coins 1) measurable_walk).mpr ((polya 1).mpr one_le_two))
  have k := lio (fun y => h y.1) (fun y => h1 _) fun (y : Lattice 1) => (sub y.1).trans_eq ?_
  · have par (x : Fin 1 → ℤ) : ∀ i j, Even (x i - x j) := fun i j => by
      rw [Subsingleton.elim i j, sub_self]; exact Even.zero
    exact fun s t => k ⟨s, par s⟩ ⟨t, par t⟩
  · rw [lintegral_neighbours, lintegral_coins, Fin.sum_univ_one,
      ← (Equiv.funUnique (Fin 1) Bool).symm.sum_comp, Fintype.sum_bool, pow_one, Nat.cast_one,
      mul_one]
    congr 3 <;> refine funext fun j => ?_ <;> obtain rfl := Subsingleton.elim j 0 <;>
      simp [simple, walk, sub_eq_add_neg]

theorem liouville_two : Liouville (neighbours 2) simple := by
  intro h h1 sub
  have mp : ∀ s, Measurable fun a => planeStep a s := fun _ => .of_discrete
  have lio := (trivial_iff_liouville (coins 2) mp).mp
    ((trivial_iff_visits (coins 2) mp).mpr plane_visits)
  have k := lio (fun y => h ![y.1, y.2]) (fun y => h1 _) fun y => (sub ![y.1, y.2]).trans_eq ?_
  · intro s t
    have e (s : Fin 2 → ℤ) : ![s 0, s 1] = s := by ext j; fin_cases j <;> rfl
    have := k (s 0, s 1) (t 0, t 1)
    simpa only [e] using this
  · have a (b c : Bool) : (finTwoArrowEquiv Bool).symm (b, c) = ![b, c] := rfl
    have p1 : simple (0, true) ![y.1, y.2] = ![y.1 + 1, y.2] := by
      ext j; fin_cases j <;> simp [simple]
    have p2 : simple (0, false) ![y.1, y.2] = ![y.1 - 1, y.2] := by
      ext j; fin_cases j <;> simp [simple, sub_eq_add_neg]
    have p3 : simple (1, true) ![y.1, y.2] = ![y.1, y.2 + 1] := by
      ext j; fin_cases j <;> simp [simple]
    have p4 : simple (1, false) ![y.1, y.2] = ![y.1, y.2 - 1] := by
      ext j; fin_cases j <;> simp [simple, sub_eq_add_neg]
    rw [lintegral_neighbours, lintegral_coins, Fin.sum_univ_two,
      ← (finTwoArrowEquiv Bool).symm.sum_comp, Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, a, p1, p2, p3, p4]
    rw [show (2 * (2 : ℕ) : ℝ≥0∞) = 2 ^ 2 by norm_num]
    congr 1
    simp [planeStep]
    ring

/-! ### All dimensions -/

variable (d : ℕ) [NeZero d]

/-- **Pólya's theorem** for the simple random walk. -/
theorem simple_polya : Visits (neighbours d) (simple (d := d)) ↔ d ≤ 2 := by
  rw [← trivial_iff_visits _ measurable_simple, trivial_iff_liouville _ measurable_simple]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · by_contra! l
    exact not_liouville l h
  · have := NeZero.ne d
    interval_cases d
    · exact absurd rfl this
    · exact liouville_one
    · exact liouville_two

theorem simple_exits_iff : Exits (ofMeasure (walkMeasure (neighbours d) (Fin d → ℤ)))
    (iterates (comapHom (chainMap simple_continuous))) ↔ d ≤ 2 :=
  (exits_iff_visits _ simple_continuous).trans (simple_polya d)

/-- **The zero-one law for the simple walk holds exactly up to dimension two.** -/
theorem simple_zero_one_iff : (∀ Z : SigmaSublocale (RandomChain (Fin d → ℤ) (neighbours d)),
    Stable (randomChain (neighbours d) simple_continuous) Z →
      (chainLaw (Fin d → ℤ) (neighbours d)).outerSub Z = 0 ∨ Z = ⊤) ↔ d ≤ 2 :=
  (zero_one_iff_visits _ simple_continuous).trans (simple_polya d)

/-- **The simple walk is minimal exactly up to dimension two.** -/
theorem simple_minimal_iff : (∀ Z : SigmaSublocale (RandomChain (Fin d → ℤ) (neighbours d)),
    Stable (randomChain (neighbours d) simple_continuous) Z → Z ≠ ⊥ → IsDense Z) ↔ d ≤ 2 :=
  (minimal_iff_visits _ simple_continuous).trans (simple_polya d)

theorem simple_no_points : IsEmpty (Point (RandomChain (Fin d → ℤ) (neighbours d))) := by
  have := samples_no_atoms (neighbours d) (r := 2⁻¹) (ENNReal.inv_lt_one.mpr ENNReal.one_lt_two)
    fun a => by
      rw [neighbours, smul_apply, Measure.count_singleton, smul_eq_mul, mul_one]
      refine ENNReal.inv_le_inv.mpr (le_mul_of_one_le_right' ?_)
      exact_mod_cast NeZero.one_le
  exact randomChain_no_points (neighbours d)

end
end MarkovChain.Polya
