/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/

import LocaleLean.Integration.ConditioningAtZero
import LocaleLean.Integration.BorelCantelli

/-! # Arbitrary apparent streams at one null sublocale

A single sequence of normalized restrictions can converge on every
finite-prefix bet to the answers of any prescribed classical stream.
Even the matching-prefix bets alone rule out a limiting probability
valuation on the random locale.
-/

open scoped ENNReal Topology
namespace CantorSpace.RareBlocks
open LocaleLean.Integration AtZero SigmaValuation Filter
noncomputable section

def matchWord (x : ℕ → Bool) (n : ℕ) : RandomOpens :=
  (prefixObservation n).cell (fun i => x i)

theorem matchWord_anti (x : ℕ → Bool) : Antitone (matchWord x) :=
  fun _ _ h => random_prefix_le h (fun i => x i)

theorem matchWord_pos (x : ℕ → Bool) (n : ℕ) : matchWord x n ≠ ⊥ := by
  intro e
  exact (prefixObservation n).positive (fun i => x i)
    ((congrArg randomValuation e).trans randomValuation.map_bot)

/-- On all fixed prefix lengths simultaneously, the same sequence of
reports concentrates on the answers specified by x. -/
theorem apparent_stream (x : ℕ → Bool) :
    ∃ V, Approach randomValuation neighborhoods V ∧
      (SigmaSublocale.iInf fun n => SigmaSublocale.openSub (V n)) = infiniteLocus average ∧
      ∀ k, Tendsto (fun n => price randomValuation (matchWord x k) (V n)) atTop (𝓝 1) := by
  have anti : Antitone neighborhoods := fun _ _ h => average.antitone (Nat.cast_le.mpr h)
  obtain ⟨V, hv, _, lim⟩ := steer NoAlarm.random_fitted anti missed_by_cover.2.2.1
    (matchWord x) (fun n => hit _ (matchWord_pos x n))
  refine ⟨V, hv, hv.same_limit, fun k => ?_⟩
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lim tendsto_const_nhds
  · filter_upwards [eventually_ge_atTop k] with n hn
    exact div_le_div_of_nonneg_right
      (ENNReal.toReal_mono (randomValuation.measure_ne_top _)
        (randomValuation.mono (inf_le_inf_left _ (matchWord_anti x hn)))) (hv.pos n).le
  · exact Eventually.of_forall (fun n => price_le_one _ _ (hv.pos n))

/-- Every finite law on this locale sends the matching-prefix
probabilities to zero, even if it lacks faithfulness. -/
theorem matchWord_vanishes (ν : SigmaValuation RandomOpens) [IsFiniteValuation ν]
    (x : ℕ → Bool) :
    Tendsto (fun k => (ν (matchWord x k)).toReal) atTop (𝓝 0) := by
  have small : Tendsto (fun k => (randomValuation (matchWord x k)).toReal) atTop (𝓝 0) := by
    have e (k) : (randomValuation (matchWord x k)).toReal = (2⁻¹ : ℝ) ^ k := by
      change (randomValuation (randomMap (prefixCylinder (fun i : Fin k => x i)).elt)).toReal = _
      rw [randomValuation_map, prefix_probability, ENNReal.toReal_pow, ENNReal.toReal_inv]
      norm_num
    simp_rw [e]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have sub : Random.ran ν ≤ Random.ran randomValuation := by
    rw [(Random.ran_eq_top_iff _ NoAlarm.random_fitted).mpr randomValuation_faithful]
    exact le_top
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  obtain ⟨δ, pos, bound⟩ := Random.uniform_of_ran_le _ _ NoAlarm.random_fitted sub he
  filter_upwards [small.eventually (gt_mem_nhds pos)] with k hk
  specialize bound (SigmaSublocale.openSub (matchWord x k))
  rw [randomValuation.outerSub_openSub, ν.outerSub_openSub] at bound
  rw [Real.dist_eq, sub_zero, abs_of_nonneg ENNReal.toReal_nonneg]
  exact bound hk

/-- Even the matching-prefix prices by themselves have no such extension. -/
theorem no_limit_law (x : ℕ → Bool) (ν : SigmaValuation RandomOpens) [IsFiniteValuation ν] :
    ¬ ∀ k, (ν (matchWord x k)).toReal = 1 := by
  intro h
  have e := matchWord_vanishes ν x
  simp_rw [h] at e
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds e)

end
end CantorSpace.RareBlocks
