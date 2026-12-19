/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/

import LocaleLean.Integration.SmallCells
import LocaleLean.Integration.DiscreteCost

/-! # Escaping mass can be detected by a predicate on a total search

Suppose probabilities of every fixed deadline converge. If the limiting
deadline probabilities stay below one, choose a subsequence and disjoint
intervals of answers capturing the escaping mass. The same subsequence
works for every binary pattern. Convergence for all predicates therefore
forces the limiting deadline probabilities to approach one.
-/

open scoped ENNReal Topology
namespace LocaleLean.Integration.Search
open SigmaCompleteLattice SigmaValuation Filter
noncomputable section
variable {X : Type*} [SigmaFrame X]

/-- Every predicate on a total natural-number answer is decidable. -/
def test (T : Set ℕ →σ X) (S : Set ℕ) : Clopen X where
  elt := T S
  compl := T Sᶜ
  isCompl' := IsCompl.of_eq
    (by rw [← T.map_inf, inf_compl_eq_bot, T.map_bot])
    (by rw [← T.map_sup, sup_compl_eq_top, T.map_top])

theorem deadline_limit (ν : SigmaValuation X) [IsProbabilityValuation ν] (T : Set ℕ →σ X) :
    Tendsto (fun k => (ν (T (Set.Iic k))).toReal) atTop (𝓝 1) := by
  have m : Monotone (fun k => T (Set.Iic k)) :=
    fun _ _ le => T.monotone (Set.Iic_subset_Iic.mpr le)
  have e : σSup (fun k => Set.Iic k) = (⊤ : Set ℕ) := by
    apply top_unique
    exact fun i _ => le_σSup Set.Iic i (Set.mem_Iic.mpr le_rfl)
  have h := tendsto_atTop_iSup (ν.mono.comp m)
  simp only [Function.comp_def] at h
  rw [← ν.σcontinuous m, ← T.map_σSup, e, T.map_top, IsProbabilityValuation.measure_top] at h
  simpa only [Function.comp_def, ENNReal.toReal_one] using
    (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp h

variable (Q : ℕ → SigmaValuation X) [∀ n, IsProbabilityValuation (Q n)] (T : Set ℕ →σ X)

private theorem joint_bound {A B C D : Set ℕ} (n : ℕ) (d : Disjoint A B)
    (sub : A ⊔ B ≤ C ⊔ D) :
    (Q n (T A)).toReal + (Q n (T B)).toReal ≤
      (Q n (T C)).toReal + (Q n (T D)).toReal := by
  have h : Disjoint (T A) (T B) := by rw [disjoint_iff, ← T.map_inf, d.eq_bot, T.map_bot]
  rw [← ENNReal.toReal_add ((Q n).measure_ne_top _) ((Q n).measure_ne_top _),
    ← (Q n).map_sup_of_Disjoint h]
  have le := T.monotone sub
  rw [T.map_sup, T.map_sup] at le
  exact (ENNReal.toReal_mono ((Q n).measure_ne_top _) ((Q n).mono le)).trans
    (AtZero.mass_sup_le _ _ _)

/-- A single schedule for all binary patterns. When every deadline
price tends to zero, the conditional prices can follow any pattern
with any prescribed positive errors. -/
theorem blocks {f : ℕ → ℝ} (lim : ∀ k,
    Tendsto (fun n => (Q n (T (Set.Iic k))).toReal) atTop (𝓝 (f k)))
    {a : ℝ} (bound : ∀ k, f k ≤ a) (N : ℕ) {e : ℕ → ℝ} (pos : ∀ i, 0 < e i) :
    ∃ t : ℕ → ℕ, StrictMono t ∧ ∀ P : Set ℕ, ∃ S : Set ℕ, S ⊆ Set.Ioi N ∧
      ∀ i, (i ∈ P → 1 - a - e i < (Q (t i) (T S)).toReal) ∧
        (i ∉ P → (Q (t i) (T S)).toReal < a - f N + e i) := by
  have step (i : ℕ) (s : ℕ × ℕ) : ∃ u : ℕ × ℕ, s.1 < u.1 ∧ s.2 < u.2 ∧
      (Q u.2 (T (Set.Iic s.1))).toReal < a + e i / 3 ∧
      f N - e i / 3 < (Q u.2 (T (Set.Iic N))).toReal ∧
      1 - e i / 3 < (Q u.2 (T (Set.Iic u.1))).toReal := by
    have p : 0 < e i / 3 := by have := pos i; positivity
    obtain ⟨n, mn, small, large⟩ := ((eventually_gt_atTop s.2).and
      (((lim s.1).eventually (gt_mem_nhds ((bound s.1).trans_lt (lt_add_of_pos_right _ p)))).and
       ((lim N).eventually (lt_mem_nhds (sub_lt_self _ p))))).exists
    obtain ⟨k, mk, hk⟩ := ((eventually_gt_atTop s.1).and
      ((deadline_limit (Q n) T).eventually (lt_mem_nhds (sub_lt_self _ p)))).exists
    exact ⟨(k, n), mk, mn, small, large, hk⟩
  choose next spec using step
  let seq : ℕ → ℕ × ℕ := Nat.rec (N, 0) next
  let k := fun i => (seq i).1
  let t := fun i => (seq (i+1)).2
  have inc : StrictMono k := strictMono_nat_of_lt_succ fun i => (spec i (seq i)).1
  refine ⟨t, strictMono_nat_of_lt_succ fun i => (spec (i+1) (seq (i+1))).2.1, fun P => ?_⟩
  let S := {x | ∃ j ∈ P, k j < x ∧ x ≤ k (j+1)}
  have later : S ⊆ Set.Ioi N := by
    rintro x ⟨j, _, l, _⟩
    exact (inc.monotone (Nat.zero_le j)).trans_lt l
  refine ⟨S, later, fun i => ?_⟩
  have small : (Q (t i) (T (Set.Iic (k i)))).toReal < a + e i / 3 :=
    (spec i (seq i)).2.2.1
  have early : f N - e i / 3 < (Q (t i) (T (Set.Iic N))).toReal :=
    (spec i (seq i)).2.2.2.1
  have large : 1 - e i / 3 < (Q (t i) (T (Set.Iic (k (i+1))))).toReal :=
    (spec i (seq i)).2.2.2.2
  constructor
  · intro hi
    have sub : Set.Iic (k (i+1)) ≤ Set.Iic (k i) ⊔ S := by
      intro x hx
      exact (le_or_gt x (k i)).imp id fun lt => ⟨i, hi, lt, hx⟩
    have le := T.monotone sub
    rw [T.map_sup] at le
    have h := (ENNReal.toReal_mono ((Q (t i)).measure_ne_top _) ((Q (t i)).mono le)).trans
      (AtZero.mass_sup_le _ _ _)
    linarith only [large, small, h, pos i]
  · intro hi
    have d : Disjoint S (Set.Iic N) :=
      Set.disjoint_left.mpr fun _ hx he => (Set.mem_Ioi.mp (later hx)).not_ge (Set.mem_Iic.mp he)
    have sub : S ⊔ Set.Iic N ≤ Set.Iic (k i) ⊔ (Set.Iic (k (i+1)))ᶜ := by
      apply sup_le _ ((Set.Iic_subset_Iic.mpr (inc.monotone (Nat.zero_le i))).trans
        (show Set.Iic (k i) ⊆ _ from le_sup_left))
      rintro x ⟨j, hj, l, r⟩
      rcases lt_or_gt_of_ne (show j ≠ i from fun eq => hi (eq ▸ hj)) with h | h
      · exact .inl (r.trans (inc.monotone h))
      · exact .inr ((inc.monotone h).trans_lt l).not_ge
    have le := joint_bound Q T (t i) d sub
    let A := test T (Set.Iic (k (i+1)))
    have split := congrArg ENNReal.toReal ((Q (t i)).map_sup_of_Disjoint A.isCompl'.disjoint)
    rw [A.isCompl'.sup_eq_top, IsProbabilityValuation.measure_top, ENNReal.toReal_one,
      ENNReal.toReal_add ((Q (t i)).measure_ne_top _) ((Q (t i)).measure_ne_top _)] at split
    dsimp only [A, test] at split
    linarith only [le, large, early, small, split]

/-- Convergence on all yes-or-no questions about a discrete answer
prevents any positive amount of mass from escaping to infinity. -/
theorem no_escape {f : ℕ → ℝ} (lim : ∀ k,
    Tendsto (fun n => (Q n (T (Set.Iic k))).toReal) atTop (𝓝 (f k)))
    (all : ∀ S, ∃ b, Tendsto (fun n => (Q n (T S)).toReal) atTop (𝓝 b))
    {r : ℝ} (hr : r < 1) : ∃ k, r < f k := by
  by_contra! bad
  let a := ⨆ k, f k
  have bdd : BddAbove (Set.range f) := ⟨r, by rintro _ ⟨k, rfl⟩; exact bad k⟩
  have lt : a < 1 := (ciSup_le bad).trans_lt hr
  let δ := (1 - a) / 4
  have pos : 0 < δ := by unfold δ; linarith
  obtain ⟨N, hN⟩ := exists_lt_of_lt_ciSup (show a - δ < ⨆ k, f k from sub_lt_self a pos)
  obtain ⟨t, mono, h⟩ := blocks Q T lim (fun k => le_ciSup bdd k) N
    (e := fun _ => δ) (fun _ => pos)
  obtain ⟨S, _, bounds⟩ := h {i | i % 2 = 0}
  obtain ⟨b, hb⟩ := all S
  have ev : StrictMono (fun i : ℕ => 2 * i) := by intro i j h; dsimp; omega
  have od : StrictMono (fun i : ℕ => 2 * i + 1) := by intro i j h; dsimp; omega
  have high : 1 - a - δ ≤ b := ge_of_tendsto
    (hb.comp (mono.comp ev).tendsto_atTop)
    (Eventually.of_forall fun i => ((bounds (2*i)).1 (by change 2*i % 2 = 0; omega)).le)
  have low : b ≤ a - f N + δ := le_of_tendsto
    (hb.comp (mono.comp od).tendsto_atTop)
    (Eventually.of_forall fun i => ((bounds (2*i+1)).2 (by change (2*i+1) % 2 ≠ 0; omega)).le)
  unfold δ at high low hN
  linarith

end
end LocaleLean.Integration.Search
