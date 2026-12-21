/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/

import LocaleLean.Integration.CoinFrequency

/-! # Independent tests on blocks and the crossing of running averages

The block [n, 2n) has mean twice the running mean at 2n minus that at n.
This lets the same strong law control blocks and prefixes. A tail test
independent of the first n coordinates can be combined with any prefix.
-/

open ProbabilityTheory MeasureTheory
namespace CantorSpace.Frequency
noncomputable section

def blockMean (n : ℕ) (x : ℕ → Bool) := frequency n (fun i => x (n + i))

theorem blockMean_eq (n : ℕ) (x : ℕ → Bool) :
    blockMean n x = 2 * frequency (n + n) x - frequency n x := by
  by_cases hz : n = 0
  · simp [hz, blockMean, frequency]
  unfold blockMean frequency
  rw [Finset.sum_range_add, Nat.cast_add]
  have hn : (0 : ℝ) < n := by positivity
  field_simp
  ring

theorem blockMean_congr {n : ℕ} {x y : ℕ → Bool}
    (h : ∀ i, n ≤ i → i < n + n → x i = y i) :
    blockMean n x = blockMean n y := by
  unfold blockMean frequency
  congr 1
  exact Finset.sum_congr rfl fun i hi => congrArg bit
    (h _ (Nat.le_add_right _ _) (Nat.add_lt_add_left (Finset.mem_range.mp hi) _))

/-- An event decided by the prefix is independent of any measurable tail event. -/
theorem prefix_tail (m : Measure Bool) [IsProbabilityMeasure m]
    (n : ℕ) {A B : Set (ℕ → Bool)} (ha : MeasurableSet A) (hb : MeasurableSet B)
    (pa : ∀ x y : ℕ → Bool, (∀ i < n, x i = y i) → (x ∈ A ↔ y ∈ A))
    (tb : ∀ x y : ℕ → Bool, (∀ i ≥ n, x i = y i) → (x ∈ B ↔ y ∈ B)) :
    streams m (A ∩ B) = streams m A * streams m B := by
  let S := Set.Iio n
  let T := Set.Ici n
  have dis : Disjoint S T := Set.disjoint_left.mpr fun i h k => (show i < n from h).not_ge k
  have ind : iIndepFun (fun i (x : ℕ → Bool) => x i) (streams m) :=
    iIndepFun_infinitePi (P := fun _ : ℕ => m) (X := fun _ b => b) (fun _ => measurable_id)
  have pair := ind.indepFun_set S T dis (fun i => measurable_pi_apply i)
  let pad (U : Set ℕ) [DecidablePred (· ∈ U)] (z : U → Bool) (i : ℕ) :=
    if hi : i ∈ U then z ⟨i, hi⟩ else false
  have mp (U : Set ℕ) [DecidablePred (· ∈ U)] : Measurable (pad U) := by
    apply Measurable.of_eval
    intro i
    unfold pad
    split
    · exact measurable_pi_apply _
    · exact measurable_const
  classical
  have eq := pair.measure_inter_preimage_eq_mul _ _
    (ha.preimage (mp S)) (hb.preimage (mp T))
  have ea : (fun x : ℕ → Bool => fun i : S => x i) ⁻¹' (pad S ⁻¹' A) = A := by
    ext x
    exact pa _ x fun i hi => dite_eq_left (show i ∈ S from hi)
  have eb : (fun x : ℕ → Bool => fun i : T => x i) ⁻¹' (pad T ⁻¹' B) = B := by
    ext x
    exact tb _ x fun i hi => dite_eq_left (show i ∈ T from hi)
  rw [ea, eb] at eq
  exact eq

/-- Once a running mean crosses r from below at a sufficiently late time,
some intermediate reading is within ε of r. -/
theorem crosses (x : ℕ → Bool) {i j : ℕ} (ij : i ≤ j)
    {r ε : ℝ} (hr : 0 ≤ r) (small : 1 / ((i : ℝ) + 1) < ε)
    (low : frequency i x < r) (high : r ≤ frequency j x) :
    ∃ k ≥ i, k ≤ j ∧ |frequency k x - r| < ε := by
  induction j, ij using Nat.le_induction with
  | base => exact (high.not_gt low).elim
  | succ j hij ih =>
    by_cases hj : r ≤ frequency j x
    · obtain ⟨k, l, u, h⟩ := ih hj
      exact ⟨k, l, by omega, h⟩
    refine ⟨j+1, by omega, le_rfl, ?_⟩
    rw [abs_of_nonneg (sub_nonneg.mpr high)]
    have prev : (∑ k ∈ Finset.range j, bit (x k)) ≤ r * j := by
      by_cases hj0 : j = 0
      · simp [hj0]
      exact ((div_lt_iff₀ (by positivity : (0 : ℝ) < j)).mp (lt_of_not_ge hj)).le
    have last : bit (x j) ≤ 1 := by cases h : x j <;> simp [bit]
    have b : 1 / ((j : ℝ) + 1) < ε :=
      (one_div_le_one_div_of_le (by positivity : (0 : ℝ) < i+1)
        (add_le_add_left (Nat.cast_le.mpr hij) 1)).trans_lt small
    rw [div_lt_iff₀ (by positivity)] at b
    rw [sub_lt_iff_lt_add, frequency, Finset.sum_range_succ, Nat.cast_succ,
      div_lt_iff₀ (by positivity)]
    linarith

end
end CantorSpace.Frequency
