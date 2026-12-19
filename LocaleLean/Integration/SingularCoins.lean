/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/

import LocaleLean.Integration.CommonRandom
import LocaleLean.Integration.FrequencyLaw

/-! # Distinct coin laws can share a dense random part of zero mass

All the finite tests of either coin remain possible in the intersection,
yet the intersection itself carries no probability law. The separation
uses the strong law only through the frequency estimates.
-/

open MeasureTheory TopologicalSpace SigmaValuation
open SigmaSublocale (openSub)
open scoped unitInterval
namespace CantorSpace.Frequency
open LocaleLean.Integration.TailLaw
noncomputable section

/-- Close to q entails far from p when the windows are separated. -/
theorem near_le_far {p q r ε : ℝ} (sep : ε + r ≤ |p - q|) (n : ℕ) :
    near q r n ≤ far p ε n := by
  intro x h
  change |frequency n x - q| < r at h
  change ε < |frequency n x - p|
  have le := sep.trans (abs_sub_le p (frequency n x) q)
  rw [abs_sub_comm p] at le
  linarith

variable (m m' : Measure Bool) [IsProbabilityMeasure m] [IsProbabilityMeasure m']

omit [IsProbabilityMeasure m] in
theorem ran_far {ε : ℝ} (h : ε < |bias m - bias m'|) :
    Random.ran (law m') ≤ infinitelyOften (far (bias m) ε) := by
  have sub := ran_near m' (sub_pos.mpr h)
  apply SigmaSublocale.le_iInf
  intro N
  refine (sub.trans (SigmaSublocale.iInf_le _ N)).trans (SigmaSublocale.openSub_mono ?_)
  apply SigmaCompleteLattice.σSup_le
  intro i
  exact le_trans (near_le_far (p := bias m) (ε := ε) (by linarith) _)
    (SigmaCompleteLattice.le_σSup (fun k => far (bias m) ε (k + N)) i)

/-- The second Ran itself, even before intersection, costs zero under
the first law. -/
theorem other_ran_null (diff : bias m ≠ bias m') :
    (law m).outerSub (Random.ran (law m')) = 0 := by
  have a := abs_pos.mpr (sub_ne_zero.mpr diff)
  exact le_zero_iff.mp (((law m).outerSub_mono (ran_far m m' (half_lt_self a))).trans
    (far_null m (half_pos a)).le)

theorem ran_coin_dense (h : ∀ b, m {b} ≠ 0) : IsDense (Random.ran (law m)) :=
  Random.ran_dense _ opens_isFitted (full_support m h)

theorem incompatible_priors (hm : ∀ b, m {b} ≠ 0) (hm' : ∀ b, m' {b} ≠ 0)
    (diff : bias m ≠ bias m') :
    let Z := Random.ran (law m) ⊓ Random.ran (law m')
    IsDense Z ∧ Z ≠ ⊥ ∧ (law m).outerSub Z = 0 ∧ (law m').outerSub Z = 0 ∧
    ¬ ∃ ν : SigmaValuation Z.Quotient, IsProbabilityValuation ν := by
  intro Z
  have d : IsDense Z := IsDense.mono (le_inf (le_densestSub (ran_coin_dense m hm))
    (le_densestSub (ran_coin_dense m' hm'))) densestSub_isDense
  have n : (law m).outerSub Z = 0 :=
    le_zero_iff.mp (((law m).outerSub_mono inf_le_right).trans (other_ran_null m m' diff).le)
  refine ⟨d, ?_, n, (Random.common_null_iff _ opens_isFitted _ Z le_rfl).mp n,
    (Random.null_inside_ran_iff_no_probability _ opens_isFitted Z inf_le_left).mp n⟩
  intro h
  rw [h] at d
  exact top_ne_bot (d ⊤ trivial)

/-- Each nondegenerate bias requires its own arbitrarily late successes,
even on the same smallest dense sublocale. -/
theorem dense_part_near (p : I) (lo : 0 < (p : ℝ)) (hi : (p : ℝ) < 1)
    {ε : ℝ} (he : 0 < ε) :
    densestSub ≤ infinitelyOften (near p ε) := by
  have h := ran_near (coin p) he
  rw [coin_bias] at h
  exact (le_densestSub (ran_coin_dense _ (coin_support p lo hi))).trans h

end
end CantorSpace.Frequency
