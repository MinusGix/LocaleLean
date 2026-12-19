/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.LowerReals.Add
import Mathlib.Data.List.Sort

/-! # Increasing approximation by sums of open steps

A finite list of test levels gives a staircase below f. Each interval between
successive levels contributes its height on the open where f exceeds the upper
level. Enumerating the nonnegative rationals exhausts every strict test.
-/

namespace LocaleLean.LowerFunction
open SigmaCompleteLattice
noncomputable section
variable {X : Type*} [SigmaFrame X]

/-- Starting at a, credit each successive increment on its threshold open.
The input levels should be sorted and at least a. -/
def staircase (f : LowerFunction X) (a : ℚ) : List ℚ → LowerFunction X
  | [] => 0
  | b :: l => staircase f b l + step (b - a) (f.above b)

/-- A nonnegative threshold q is passed precisely on the join of the listed
tests whose levels exceed a + q. Stated by its universal property. -/
theorem staircase_above_le_iff (f : LowerFunction X) {a q : ℚ} {l : List ℚ}
    (hl : (a :: l).Pairwise (· ≤ ·)) (hq : 0 ≤ q) (U : X) :
    (staircase f a l).above q ≤ U ↔ ∀ r ∈ l, a + q < r → f.above r ≤ U := by
  induction l generalizing a q U with
  | nil => simp [staircase, zero_above, not_lt.mpr hq]
  | cons b l ih =>
    obtain ⟨ha, ht⟩ := List.pairwise_cons.mp hl
    have hab := ha b (by simp)
    have bound (r : ℚ) (hr : 0 ≤ r) : (staircase f b l).above r ≤ f.above b :=
      (ih ht hr _).mpr fun s _ hs => f.antitone (by linarith)
    rw [staircase, add_step_above]
    by_cases h : a + q < b
    · rw [(staircase f b l).negative _ (by linarith : q - (b - a) < 0), inf_top_eq,
        sup_eq_right.mpr (bound q hq)]
      constructor
      · intro hb r hr _
        rcases List.mem_cons.mp hr with rfl | hr
        · exact hb
        · exact (f.antitone ((List.pairwise_cons.mp ht).1 _ hr)).trans hb
      · exact fun H => H b (by simp) h
    · have hr : 0 ≤ q - (b - a) := by linarith
      rw [inf_eq_right.mpr (bound _ hr),
        sup_eq_right.mpr ((staircase f b l).antitone (by linarith)), ih ht hr]
      constructor
      · intro H r hm hlt
        rcases List.mem_cons.mp hm with rfl | hm
        · exact (h hlt).elim
        · exact H r hm (by linarith)
      · exact fun H r hm hlt => H r (List.mem_cons_of_mem _ hm) (by linarith)

/-- A sequence of nested finite sets of nonnegative test levels. -/
private theorem levels_exist :
    ∃ L : ℕ → List ℚ, (∀ n, (0 :: L n).Pairwise (· ≤ ·)) ∧
      (∀ i j, i ≤ j → L i ⊆ L j) ∧ (∀ r, 0 ≤ r → ∃ n, r ∈ L n) := by
  obtain ⟨e, he⟩ := exists_surjective_nat ℚ
  let L (n : ℕ) := ((List.range n).map (fun i => max 0 (e i))).insertionSort (· ≤ ·)
  have mem (r : ℚ) (n : ℕ) : r ∈ L n ↔ ∃ i < n, max 0 (e i) = r := by
    simp only [L, List.mem_insertionSort, List.mem_map, List.mem_range]
  refine ⟨L, ?_, ?_, ?_⟩
  · intro n
    refine List.pairwise_cons.mpr ⟨?_, List.pairwise_insertionSort _ _⟩
    intro r hr
    obtain ⟨i, _, rfl⟩ := (mem r n).mp hr
    exact le_max_left _ _
  · intro i j hij r hr
    obtain ⟨k, hk, h⟩ := (mem r i).mp hr
    exact (mem r j).mpr ⟨k, hk.trans_le hij, h⟩
  · intro r hr
    obtain ⟨i, rfl⟩ := he r
    exact ⟨i + 1, (mem _ _).mpr ⟨i, Nat.lt_succ_self _, max_eq_right hr⟩⟩

/-- Every lower function is the increasing supremum of finite sums of rational
steps on nested opens. No finiteness, spatiality or clopen basis is required. -/
theorem exists_staircase (f : LowerFunction X) :
    ∃ L : ℕ → List ℚ, (∀ n, (0 :: L n).Pairwise (· ≤ ·)) ∧
      Monotone (fun n => staircase f 0 (L n)) ∧
      supSeq (fun n => staircase f 0 (L n)) = f := by
  obtain ⟨L, sorted, inc, exhaustive⟩ := levels_exist
  refine ⟨L, sorted, ?_, ?_⟩
  · intro i j hij q
    by_cases hq : q < 0
    · rw [(staircase f 0 (L j)).negative _ hq]; exact le_top
    have h := le_of_not_gt hq
    apply (staircase_above_le_iff f (sorted i) h _).mpr
    exact fun r hr => (staircase_above_le_iff f (sorted j) h _).mp le_rfl r (inc i j hij hr)
  · apply le_antisymm
    · apply supSeq_le
      intro n q
      by_cases hq : q < 0
      · rw [f.negative _ hq]; exact le_top
      apply (staircase_above_le_iff f (sorted n) (le_of_not_gt hq) _).mpr
      exact fun r _ h => f.antitone (by linarith)
    · intro q
      by_cases hq : q < 0
      · rw [(supSeq _).negative _ hq]; exact le_top
      have h := le_of_not_gt hq
      rw [f.rounded q]
      apply higher_le
      intro r hr
      obtain ⟨i, hi⟩ := exhaustive r (h.trans hr.le)
      exact ((staircase_above_le_iff f (sorted i) h _).mp le_rfl r hi (by simpa using hr)).trans
        (le_supSeq (fun n => staircase f 0 (L n)) i q)

/-- Prove a property of every lower function by adding one open step at a
time and passing to increasing limits. -/
@[elab_as_elim] theorem induction_on (f : LowerFunction X) {P : LowerFunction X → Prop}
    (zero : P 0)
    (add_step : ∀ g c U, 0 ≤ c → P g → P (g + step c U))
    (limit : ∀ g : ℕ → LowerFunction X, Monotone g → (∀ i, P (g i)) → P (supSeq g)) :
    P f := by
  obtain ⟨L, hs, hm, he⟩ := f.exists_staircase
  have finite (a : ℚ) (l : List ℚ) (hl : (a :: l).Pairwise (· ≤ ·)) : P (staircase f a l) := by
    induction l generalizing a with
    | nil => exact zero
    | cons b l ih =>
      obtain ⟨ha, ht⟩ := List.pairwise_cons.mp hl
      exact add_step _ _ _ (sub_nonneg.mpr (ha b (by simp))) (ih b ht)
  exact he ▸ limit _ hm (fun i => finite _ _ (hs i))

end
end LocaleLean.LowerFunction
