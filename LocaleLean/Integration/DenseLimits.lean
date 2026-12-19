/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/

import LocaleLean.Integration.LimitCriterion

/-! # All probability laws as limits at a single dense null sublocale

Every fixed clopen question can acquire the requested limiting price.
The same reports cannot converge to a σ-law on all opens. For the
original fair probabilities we can even preserve every n-toss bet at
stage n exactly.
-/

open scoped ENNReal Topology
namespace CantorSpace
open LocaleLean.Integration AtZero SigmaValuation Filter
noncomputable section

theorem random_small_cells : SmallCells randomValuation := by
  intro ε pos
  have lim : Tendsto (fun n : ℕ => (2⁻¹ : ℝ) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨n, h⟩ := (lim.eventually (gt_mem_nhds pos)).exists
  refine ⟨prefixObservation n, fun i => ?_⟩
  change Fin n → Bool at i
  change (randomValuation (randomMap (prefixCylinder (n := n) i).elt)).toReal ≤ ε
  rw [randomValuation_map, prefix_probability, ENNReal.toReal_pow, ENNReal.toReal_inv]
  simpa using h.le

namespace RareBlocks

theorem neighborhoods_anti : Antitone neighborhoods :=
  fun _ _ h => average.antitone (Nat.cast_le.mpr h)

theorem compatible (ν : SigmaValuation RandomOpens) :
    Compatible randomValuation ν neighborhoods := by
  intro j W z
  have e := dense_tail j W ((randomValuation_faithful _ _ bot_le
    (randomValuation.map_bot.trans z.symm)).symm)
  rw [e, ν.map_bot]

/-- At the same null sublocale and along the same filter of reports,
the limiting clopen prices can be those of any chosen probability law. -/
theorem any_clopen_law (ν : SigmaValuation RandomOpens) [IsProbabilityValuation ν] :
    ∃ V, Approach randomValuation neighborhoods V ∧
      (SigmaSublocale.iInf fun n => SigmaSublocale.openSub (V n)) = infiniteLocus average ∧
      ClopenLimit randomValuation ν V ∧
      ∀ ρ : SigmaValuation RandomOpens, IsProbabilityValuation ρ →
        ¬ ∀ W, Tendsto (fun n => price randomValuation W (V n)) atTop (𝓝 (ρ W).toReal) := by
  obtain ⟨V, a, c, _⟩ := (compatible ν).limit NoAlarm.random_fitted random_small_cells
    coinReports_generate neighborhoods_anti missed_by_cover.2.2.1
  exact ⟨V, a, a.same_limit, c, fun ρ _ => a.no_open_limit NoAlarm.random_fitted
    neighborhoods_anti missed_by_cover.2.2.1 ρ⟩

/-- Exactly matching every n-toss price at stage n is possible just for
laws positive on every nonzero open. -/
theorem exact_prefixes_iff (ν : SigmaValuation RandomOpens) [IsProbabilityValuation ν] :
    (∃ V, Approach randomValuation neighborhoods V ∧ Matches coinReports ν V) ↔
      ∀ W, ν W = 0 → W = ⊥ := by
  rw [matches_iff NoAlarm.random_fitted random_small_cells coinReports_generate
    neighborhoods_anti missed_by_cover.2.2.1, and_iff_right (compatible ν)]
  constructor
  · intro ex W z
    obtain ⟨C, rfl, hc⟩ := random_prefix_cover W
    apply densest_σSup_eq_bot.mpr
    intro i
    have zero := le_zero_iff.mp ((ν.mono
      (SigmaCompleteLattice.le_σSup (fun j => (C j).elt) i)).trans z.le)
    rcases hc i with e | ⟨n, w, e⟩
    · rw [e]
      rfl
    rw [e] at zero
    obtain ⟨k, hk⟩ := ex n w zero
    exact ((prefixObservation n).positive w (compatible randomValuation k _ hk)).elim
  intro supp n i z
  exact ⟨0, by rw [supp _ z, inf_bot_eq, randomValuation.map_bot]⟩

/-- The shrinking reports may give exactly the original prices on all
bets decided by the first n tosses, simultaneously at stage n. -/
theorem fair_prefixes :
    ∃ V, Approach randomValuation neighborhoods V ∧ Matches coinReports randomValuation V ∧
      ClopenLimit randomValuation randomValuation V := by
  obtain ⟨V, a, h⟩ := (exact_prefixes_iff randomValuation).mpr fun W z =>
    (randomValuation_faithful ⊥ W bot_le (randomValuation.map_bot.trans z.symm)).symm
  exact ⟨V, a, h, (h.lower coinReports_generate).clopen a.pos⟩

end RareBlocks
end
end CantorSpace
