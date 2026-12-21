/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.OptimalCertificate
import LocaleLean.Integration.AtomicObservers

/-! # An exact task with no finite-mean certificate

Under the law with tail P(N ≥ n) = 1/(n+1), every integer revealing
N has infinite mean. Giving the answer itself is already optimal.
-/

open scoped ENNReal
namespace LocaleLean.Integration.Atomic.Harmonic
open SigmaValuation EventTask
noncomputable section

def weight (n : ℕ) : ℝ := 1 / (((n : ℝ) + 1) * (n + 2))

theorem positive (n : ℕ) : 0 < weight n := by unfold weight; positivity

theorem decreasing : Antitone weight := by
  intro i j le
  have h : (i : ℝ) ≤ j := by exact_mod_cast le
  exact one_div_le_one_div_of_le (by positivity) (by gcongr)

theorem initial (n : ℕ) :
    ∑ i ∈ Finset.range n, weight i = 1 - 1 / (n + 1 : ℝ) := by
  let g (m : ℕ) : ℝ := 1 / (m + 1 : ℝ)
  have eq (i) : weight i = g i - g (i+1) := by
    unfold weight g
    push_cast
    rw [show (i : ℝ) + 1 + 1 = i + 2 by ring]
    field_simp
    ring
  simp_rw [eq]
  rw [Finset.sum_range_sub']
  simp [g]

theorem total : ∑' i, ENNReal.ofReal (weight i) = 1 := by
  have pos (i) := (positive i).le
  have sum : HasSum weight 1 := by
    rw [hasSum_iff_tendsto_nat_of_nonneg pos]
    simp_rw [initial]
    simpa only [sub_zero] using
      (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_one_div_add_atTop_nhds_zero_nat
  rw [← ENNReal.ofReal_tsum_of_nonneg pos sum.summable, sum.tsum_eq, ENNReal.ofReal_one]

theorem divergent : ¬ Summable (fun k : ℕ => 1 / ((k : ℝ) + 2)) := by
  let f (k : ℕ) := 1 / ((k : ℝ) + 2)
  intro h
  obtain ⟨n, small⟩ := ((tendsto_sum_nat_add f).eventually_lt_const
    (show (0 : ℝ) < 1/2 by norm_num)).exists
  have bound : ∑ i ∈ Finset.range (n+1), f (i+n) ≤ ∑' i, f (i+n) :=
    ((summable_nat_add_iff (f := f) n).mpr h).sum_le_tsum _
      (fun _ _ => by unfold f; positivity)
  have le : (n+1) • (1 / ((n : ℝ) + n + 2)) ≤ ∑ i ∈ Finset.range (n+1), f (i+n) := by
    conv_lhs => arg 1; rw [← Finset.card_range (n+1)]
    apply Finset.card_nsmul_le_sum
    intro i mem
    have ni : (i : ℝ) ≤ n := by exact_mod_cast Nat.le_of_lt_succ (Finset.mem_range.mp mem)
    unfold f
    push_cast
    exact one_div_le_one_div_of_le (by positivity) (by gcongr)
  have low : (n+1) • (1 / ((n : ℝ) + n + 2)) = (1/2 : ℝ) := by
    rw [nsmul_eq_mul]
    push_cast
    field_simp
    ring
  exact small.not_ge (low.ge.trans (le.trans bound))

/-- The region identifies a single outcome. -/
def task : LowerSet (Set ℕ) := oneMember (fun n => {n})

local notation "label" => (SigmaFrameHom.id : Set ℕ →σ Set ℕ)

theorem coarsest : Coarsest task label :=
  ⟨fun i => ⟨i, le_rfl⟩, fun _ h => h⟩

theorem tail {ν : SigmaValuation (Set ℕ)} [IsProbabilityValuation ν]
    (pmf : ∀ i, ν {i} = ENNReal.ofReal (weight i)) (n : ℕ) :
    ν (Set.Ioi n) = ENNReal.ofReal (1 / ((n : ℝ) + 2)) := by
  have c := cell_tail label n
  have e := ν.map_sup_of_Disjoint c.disjoint
  rw [c.sup_eq_top, IsProbabilityValuation.measure_top,
    ν.map_partialSup_eq_sum (cell_disjoint label)] at e
  change 1 = (∑ i ∈ Finset.range (n+1), ν {i}) + ν (Set.Ioi n) at e
  simp_rw [pmf] at e
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => (positive i).le), initial,
    Nat.cast_succ, show (n : ℝ)+1+1 = n+2 by ring] at e
  apply (ENNReal.add_right_inj (ENNReal.ofReal_ne_top (r := 1 - 1 / ((n : ℝ) + 2)))).mp
  rw [← e, ← ENNReal.ofReal_add (sub_nonneg.mpr (one_div_le_one_div_of_le
    (show (0 : ℝ) < 1 by norm_num) (show 1 ≤ (n : ℝ) + 2 by linarith) |>.trans (by norm_num)))
    (by positivity), sub_add_cancel, ENNReal.ofReal_one]

theorem infinite :
    ∃ ν : SigmaValuation (Set ℕ), IsProbabilityValuation ν ∧ Random.IsFaithful ν ∧
      (∀ i, ν {i} = ENNReal.ofReal (weight i)) ∧
      (∀ n, remaining ν task (n+1) = ENNReal.ofReal (1 / ((n : ℝ) + 2))) ∧
      ∀ a, Sufficient task a → Search.mean ν a = ∞ := by
  obtain ⟨ν, p, faithful, masses⟩ := weighted id Function.surjective_id _
    (fun i => ENNReal.ofReal_pos.mpr (positive i)) total
  have pmf : ∀ i, ν {i} = ENNReal.ofReal (weight i) := masses Function.injective_id
  have anti : Antitone (fun i => ν (cells label i)) := by
    intro i j le
    change ν {j} ≤ ν {i}
    rw [pmf, pmf]
    exact ENNReal.ofReal_le_ofReal (decreasing le)
  have eq (n) := (Coarsest.remaining_eq ν (P := task) coarsest anti n).trans (tail pmf n)
  refine ⟨ν, p, faithful, pmf, eq, fun a good => ?_⟩
  by_contra finite
  have fin := ne_top_of_le_ne_top finite (profile_le_mean ν task good)
  have h := ENNReal.summable_toReal fin
  apply divergent
  exact h.congr fun n => by rw [eq n, ENNReal.toReal_ofReal (by positivity)]

end
end LocaleLean.Integration.Atomic.Harmonic
