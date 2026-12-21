/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Measure.ReturnSum
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Analysis.PSeries

/-! # Pólya's theorem for coin walks

Toss `d` fair coins at each step, and move every one of `d` integer coordinates up
or down by one. Coordinates that are all even become all odd, and the other way
round, so the walk lives on the lattice of points whose coordinates are all even or
all odd. It is recurrent exactly when `d ≤ 2` (`polya`).

The probability of being back after `2n` steps is `(centralBinom n / 4 ^ n) ^ d`,
and the square of `centralBinom n / 4 ^ n` lies between `1 / (4 n)` and
`1 / (2 n + 1)`.

For `d = 2` the lattice, turned by 45 degrees, is the plane with the walk
that picks one of the four neighbours (`plane_visits`).
-/

open MeasureTheory Set Filter
open scoped ENNReal

namespace MarkovChain
namespace Polya

/-! ### One coordinate -/

/-- The probability that `n` fair steps add up to `-k`. -/
noncomputable def coin : ℕ → ℤ → ℝ≥0∞
  | 0, k => if k = 0 then 1 else 0
  | n + 1, k => (coin n (k + 1) + coin n (k - 1)) / 2

/-- Binomial coefficients with an integer lower index. -/
def binom (n : ℕ) (i : ℤ) : ℕ := if 0 ≤ i then n.choose i.toNat else 0

theorem binom_succ (n : ℕ) (i : ℤ) : binom (n + 1) i = binom n i + binom n (i - 1) := by
  rcases lt_trichotomy i 0 with h | rfl | h
  · simp only [binom, not_le.mpr h, not_le.mpr (show i - 1 < 0 by omega), ite_false, add_zero]
  · simp [binom]
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, i = k + 1 := ⟨(i - 1).toNat, by omega⟩
    simp only [binom, show (0 : ℤ) ≤ (k : ℤ) + 1 by omega, add_sub_cancel_right,
      show (0 : ℤ) ≤ (k : ℤ) by omega, ite_true, Int.toNat_natCast,
      show ((k : ℤ) + 1).toNat = k + 1 by omega]
    rw [Nat.choose_succ_succ, add_comm]

theorem coin_eq (n : ℕ) : ∀ i : ℤ, coin n (2 * i - n) = binom n i / 2 ^ n := by
  induction n with
  | zero =>
    intro i
    rcases lt_trichotomy i 0 with h | rfl | h
    · simp [coin, binom, not_le.mpr h, h.ne]
    · simp [coin, binom]
    · simp [coin, binom, h.le, h.ne', Nat.choose_eq_zero_of_lt (show 0 < i.toNat by omega)]
  | succ n ih =>
    intro i
    have a : 2 * i - (n + 1 : ℕ) + 1 = 2 * i - n := by push_cast; ring
    have b : 2 * i - (n + 1 : ℕ) - 1 = 2 * (i - 1) - n := by push_cast; ring
    rw [coin, a, b, ih, ih, binom_succ, ← ENNReal.add_div, Nat.cast_add, pow_succ,
      div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_assoc,
      ENNReal.mul_inv (.inr ENNReal.ofNat_ne_top) (.inr two_ne_zero)]

theorem coin_odd (n : ℕ) : ∀ k : ℤ, ¬ Even (k + n) → coin n k = 0 := by
  induction n with
  | zero =>
    intro k h
    have : k ≠ 0 := by rintro rfl; exact h (by simp)
    simp [coin, this]
  | succ n ih =>
    intro k h
    rw [coin, ih _ (by push_cast at h; rwa [show k + 1 + n = k + (n + 1) by ring]),
      ih _ (by
        push_cast at h
        rw [show k - 1 + n = k + (n + 1) - 2 by ring, Int.even_sub]
        exact fun e => h (e.mpr even_two)), add_zero, ENNReal.zero_div]

theorem coin_ne_zero {n : ℕ} {k : ℤ} (par : Even (k + n)) (le : |k| ≤ n) : coin n k ≠ 0 := by
  obtain ⟨i, hi⟩ := par
  have b := abs_le.mp le
  obtain rfl : k = 2 * i - n := by omega
  have i0 : 0 ≤ i := by omega
  rw [coin_eq, binom, ite_eq_left i0]
  refine (ENNReal.div_pos ?_ (by finiteness)).ne'
  exact_mod_cast (Nat.choose_pos (by omega)).ne'

/-- The chance that one coordinate is back after `2n` steps. -/
noncomputable def back (n : ℕ) : ℝ := n.centralBinom / 4 ^ n

theorem back_pos (n : ℕ) : 0 < back n :=
  div_pos (by exact_mod_cast n.centralBinom_pos) (by positivity)

theorem back_le_one (n : ℕ) : back n ≤ 1 :=
  (div_le_one (by positivity)).mpr (by exact_mod_cast n.centralBinom_le_four_pow)

theorem coin_back (n : ℕ) : coin (2 * n) 0 = ENNReal.ofReal (back n) := by
  have k := coin_eq (2 * n) n
  rw [show 2 * (n : ℤ) - (2 * n : ℕ) = 0 by push_cast; ring] at k
  rw [k, back, ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num),
    ENNReal.ofReal_natCast, pow_mul, binom, ite_eq_left (Int.natCast_nonneg n), Int.toNat_natCast,
    Nat.centralBinom_eq_two_mul_choose]
  norm_num

theorem coin_not_back (n : ℕ) : coin (2 * n + 1) 0 = 0 :=
  coin_odd _ _ (by push_cast; rw [zero_add, Int.not_even_iff_odd]; exact ⟨n, rfl⟩)

theorem back_succ (n : ℕ) : back (n + 1) = back n * ((2 * n + 1) / (2 * n + 2)) := by
  have k : ((n : ℝ) + 1) * (n + 1).centralBinom = 2 * (2 * n + 1) * n.centralBinom := by
    exact_mod_cast n.succ_mul_centralBinom_succ
  have n1 : (n : ℝ) + 1 ≠ 0 := by positivity
  unfold back
  rw [pow_succ]
  field_simp
  linear_combination 2 * k

/-- `1 / (4 n) ≤ back n ^ 2`. -/
theorem le_back_sq (n : ℕ) : 1 ≤ 4 * (n + 1 : ℝ) * back (n + 1) ^ 2 := by
  induction n with
  | zero => norm_num [back, Nat.centralBinom]
  | succ n ih =>
    refine ih.trans ?_
    rw [back_succ (n + 1)]
    push_cast
    have p : (0 : ℝ) < n + 1 := by positivity
    have q : (n + 1 : ℝ) ≤ (n + 1 + 1) * ((2 * (n + 1) + 1) / (2 * (n + 1) + 2)) ^ 2 := by
      rw [div_pow, ← mul_div_assoc, le_div_iff₀ (by positivity)]
      nlinarith
    have := mul_le_mul_of_nonneg_right q (sq_nonneg (back (n + 1)))
    rw [mul_pow]
    linarith

/-- `back n ^ 2 ≤ 1 / (2 n + 1)`. -/
theorem back_sq_le (n : ℕ) : back n ^ 2 * (2 * n + 1) ≤ 1 := by
  induction n with
  | zero => norm_num [back, Nat.centralBinom]
  | succ n ih =>
    refine le_trans ?_ ih
    rw [back_succ]
    push_cast
    have p : (0 : ℝ) ≤ n := by positivity
    have q : ((2 * n + 1) / (2 * n + 2) : ℝ) ^ 2 * (2 * (n + 1) + 1) ≤ 2 * n + 1 := by
      rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith
    have := mul_le_mul_of_nonneg_left q (sq_nonneg (back n))
    rw [mul_pow]
    linarith

/-- The return chances have a finite sum exactly from dimension three on. -/
theorem summable_back (d : ℕ) : Summable (fun n => back n ^ d) ↔ 3 ≤ d := by
  constructor
  · intro h
    by_contra! l
    have le (n) : back n ^ 2 ≤ back n ^ d :=
      pow_le_pow_of_le_one (back_pos n).le (back_le_one n) (by omega)
    have h2 := (summable_nat_add_iff 1).mpr
      (h.of_nonneg_of_le (fun n => sq_nonneg (back n)) le)
    have harm : Summable fun n : ℕ => (4 : ℝ)⁻¹ * (1 / ((n + 1 : ℕ) : ℝ)) := by
      refine h2.of_nonneg_of_le (fun n => by positivity) fun n => ?_
      have := le_back_sq n
      push_cast
      rw [← one_div, div_mul_div_comm, one_mul, div_le_iff₀ (by positivity)]
      linarith
    exact Real.not_summable_one_div_natCast
      ((summable_nat_add_iff 1).mp ((summable_mul_left_iff (by norm_num)).mp harm))
  · intro l
    have p : Summable fun n : ℕ => 1 / ((n + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ) :=
      (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_rpow.mpr (by norm_num))
    refine p.of_nonneg_of_le (fun n => (pow_pos (back_pos n) d).le) fun n => ?_
    have n1 : (0 : ℝ) < (n + 1 : ℕ) := by positivity
    refine (pow_le_pow_of_le_one (back_pos n).le (back_le_one n) l).trans ?_
    have sq : back n ^ 2 ≤ 1 / ((n + 1 : ℕ) : ℝ) := by
      rw [le_div_iff₀ n1]
      refine le_trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)) (back_sq_le n)
      push_cast
      linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have e : back n ^ 3 = (back n ^ 2) ^ (3 / 2 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (back_pos n).le]
      norm_num
    rw [e]
    refine (Real.rpow_le_rpow (sq_nonneg _) sq (by norm_num)).trans_eq ?_
    rw [Real.div_rpow zero_le_one n1.le, Real.one_rpow]

/-! ### Several coordinates -/

/-- Points whose coordinates are all even or all odd. -/
abbrev Lattice (d : ℕ) := {x : Fin d → ℤ // ∀ i j, Even (x i - x j)}

/-- Every coordinate moves by one, as told by its own coin. -/
def walk {d : ℕ} (a : Fin d → Bool) (x : Lattice d) : Lattice d :=
  ⟨fun j => if a j then x.1 j + 1 else x.1 j - 1, fun i j => by
    have h := x.2 i j
    dsimp only
    split_ifs
    · rwa [add_sub_add_right_eq_sub]
    · rw [show x.1 i + 1 - (x.1 j - 1) = x.1 i - x.1 j + 2 by ring]; exact h.add even_two
    · rw [show x.1 i - 1 - (x.1 j + 1) = x.1 i - x.1 j - 2 by ring]; exact h.sub even_two
    · rwa [sub_sub_sub_cancel_right]⟩

/-- All outcomes of `d` tosses are equally likely. -/
noncomputable def coins (d : ℕ) : Measure (Fin d → Bool) := ((2 : ℝ≥0∞) ^ d)⁻¹ • Measure.count

theorem lintegral_coins (d : ℕ) (f : (Fin d → Bool) → ℝ≥0∞) :
    ∫⁻ a, f a ∂coins d = (2 ^ d)⁻¹ * ∑ a, f a := by
  rw [coins, lintegral_smul_measure, lintegral_count, tsum_fintype, smul_eq_mul]

instance (d : ℕ) : IsProbabilityMeasure (coins d) := ⟨by
  have k := lintegral_coins d fun _ => 1
  rw [lintegral_one] at k
  rw [k, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    nsmul_one, Nat.cast_pow, Nat.cast_ofNat]
  exact ENNReal.inv_mul_cancel (by positivity) (by finiteness)⟩

theorem measurable_walk {d : ℕ} (s : Lattice d) : Measurable fun a => walk a s :=
  .of_discrete

theorem prob_walk {d : ℕ} (n : ℕ) (s t : Lattice d) :
    prob (coins d) walk n s t = ∏ j, coin n (s.1 j - t.1 j) := by
  classical
  induction n generalizing s with
  | zero =>
    rw [prob_zero]
    split_ifs with h
    · subst h; simp [coin]
    · have : ∃ j, s.1 j ≠ t.1 j := by
        by_contra! c
        exact h (Subtype.ext (funext c))
      obtain ⟨j, hj⟩ := this
      exact (Finset.prod_eq_zero (Finset.mem_univ j) (by simp [coin, sub_eq_zero, hj])).symm
  | succ n ih =>
    rw [prob_succ _ measurable_walk]
    simp only [ih]
    rw [lintegral_coins]
    have e (j) : coin (n + 1) (s.1 j - t.1 j) =
        2⁻¹ * ∑ b : Bool, coin n ((if b then s.1 j + 1 else s.1 j - 1) - t.1 j) := by
      rw [coin, Fintype.sum_bool, div_eq_mul_inv, mul_comm]
      simp only [ite_true, Bool.false_eq_true, ite_false]
      rw [show s.1 j + 1 - t.1 j = s.1 j - t.1 j + 1 by ring,
        show s.1 j - 1 - t.1 j = s.1 j - t.1 j - 1 by ring]
    simp only [e]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Finset.prod_univ_sum, Fintype.piFinset_univ, ENNReal.inv_pow]
    rfl

/-- The origin. -/
def origin (d : ℕ) : Lattice d := ⟨0, fun _ _ => by simp⟩

theorem prob_back (d n : ℕ) :
    prob (coins d) walk (2 * n) (origin d) (origin d) = ENNReal.ofReal (back n ^ d) := by
  rw [prob_walk]
  simp only [sub_self, coin_back, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [ENNReal.ofReal_pow (back_pos n).le]

theorem reach (d : ℕ) (t : Lattice d) : ∃ n, prob (coins d) walk n (origin d) t ≠ 0 := by
  obtain rfl | ⟨⟨i₀⟩⟩ := (isEmpty_or_nonempty (Fin d)).imp (fun h => by simpa using h) id
  · exact ⟨0, by rw [prob_walk]; simp⟩
  let N : ℕ := ∑ j, (t.1 j).natAbs
  refine ⟨2 * N + (t.1 i₀).natAbs, ?_⟩
  rw [prob_walk]
  refine Finset.prod_ne_zero_iff.mpr fun j _ => coin_ne_zero ?_ ?_
  · have a : Even (t.1 i₀ - t.1 j) := t.2 i₀ j
    change Even (0 - t.1 j + _)
    push_cast
    have b : Even (t.1 i₀ - |t.1 i₀|) := by
      rcases abs_choice (t.1 i₀) with h | h <;> rw [h]
      · simp
      · exact ⟨t.1 i₀, by ring⟩
    obtain ⟨u, hu⟩ := a
    obtain ⟨v, hv⟩ := b
    exact ⟨u - v + N, by push_cast [N]; linarith⟩
  · have a : (t.1 j).natAbs ≤ N :=
      Finset.single_le_sum (f := fun j => (t.1 j).natAbs) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ j)
    change |0 - t.1 j| ≤ _
    rw [zero_sub, abs_neg, Int.abs_eq_natAbs]
    exact_mod_cast (by omega : (t.1 j).natAbs ≤ 2 * N + (t.1 i₀).natAbs)

/-- **Pólya's theorem** for `d` independent fair coins. -/
theorem polya (d : ℕ) : Visits (coins d) (walk (d := d)) ↔ d ≤ 2 := by
  rw [visits_iff_sum _ measurable_walk (origin d), and_iff_right (reach d)]
  have ev : ∑' n, prob (coins d) walk (2 * n) (origin d) (origin d) =
      ∑' n, ENNReal.ofReal (back n ^ d) := tsum_congr (prob_back d)
  have pos (n) : 0 ≤ back n ^ d := (pow_pos (back_pos n) d).le
  have fin : ∑' n, ENNReal.ofReal (back n ^ d) ≠ ⊤ ↔ 3 ≤ d := by
    rw [← summable_back]
    exact ⟨fun h => (ENNReal.summable_toReal h).congr fun n => ENNReal.toReal_ofReal (pos n),
      fun h => h.tsum_ofReal_ne_top⟩
  constructor
  · intro h
    by_contra! l
    refine fin.mpr l ?_
    have odd : ∑' n, prob (coins d) walk (2 * n + 1) (origin d) (origin d) = 0 := by
      rw [tsum_eq_zero_iff]
      intro n
      rw [prob_walk]
      exact Finset.prod_eq_zero (Finset.mem_univ ⟨0, by omega⟩)
        ((congrArg _ (sub_self _)).trans (coin_not_back n))
    have split := tsum_even_add_odd (f := fun n => prob (coins d) walk n (origin d) (origin d))
      CompleteLattice.summable CompleteLattice.summable
    rw [odd, add_zero, h] at split
    rw [← ev, split]
  · intro l
    have top : ∑' n, ENNReal.ofReal (back n ^ d) = ⊤ := not_not.mp fun c => by
      have := fin.mp c
      omega
    refine top_unique ?_
    rw [← top, ← ev]
    exact tsum_comp_le_tsum_of_injective (fun a b h => by simpa using h)
      fun n => prob (coins d) walk n (origin d) (origin d)

/-! ### The plane -/

/-- Go to one of the four neighbours: the first coin picks the direction, and the axis
depends on whether the two coins agree. -/
def planeStep (a : Fin 2 → Bool) (x : ℤ × ℤ) : ℤ × ℤ :=
  if a 0 = a 1 then (if a 0 then (x.1 + 1, x.2) else (x.1 - 1, x.2))
  else if a 0 then (x.1, x.2 + 1) else (x.1, x.2 - 1)

/-- Turn the plane by 45 degrees. -/
def turn (x : ℤ × ℤ) : Lattice 2 := ⟨![x.1 + x.2, x.1 - x.2], by
  have h : Even (x.1 + x.2 - (x.1 - x.2)) := ⟨x.2, by ring⟩
  have h' : Even (x.1 - x.2 - (x.1 + x.2)) := ⟨-x.2, by ring⟩
  intro i j
  fin_cases i <;> fin_cases j
  · simp
  · exact h
  · exact h'
  · simp⟩

theorem turn_injective : Function.Injective turn := by
  intro x y h
  have a : x.1 + x.2 = y.1 + y.2 := congrFun (congrArg Subtype.val h) 0
  have b : x.1 - x.2 = y.1 - y.2 := congrFun (congrArg Subtype.val h) 1
  exact Prod.ext (by omega) (by omega)

theorem turn_step (a : Fin 2 → Bool) (x : ℤ × ℤ) : turn (planeStep a x) = walk a (turn x) := by
  refine Subtype.ext (funext fun j => ?_)
  unfold planeStep turn walk
  rcases h0 : a 0 <;> rcases h1 : a 1 <;> fin_cases j <;> simp [h0, h1] <;> ring

theorem turn_chain (n : ℕ) (ω : ℕ → Fin 2 → Bool) (x : ℤ × ℤ) :
    turn ((chain planeStep)^[n] (ω, x)).2 = ((chain walk)^[n] (ω, turn x)).2 := by
  induction n generalizing ω x with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, chain, chain, ih, turn_step]

/-- **The walk to a random neighbour in the plane is recurrent.** -/
theorem plane_visits : Visits (coins 2) planeStep := fun s t =>
  (((polya 2).mpr le_rfl) (turn s) (turn t)).mono fun ω ⟨n, hn⟩ =>
    ⟨n, turn_injective ((turn_chain n ω s).trans hn)⟩

end Polya
end MarkovChain
