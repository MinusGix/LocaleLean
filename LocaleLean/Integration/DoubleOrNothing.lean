/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.MartingaleDivergence
import LocaleLean.Integration.NoAlarmMartingale

/-! # Double or nothing on the random quotient

Start with one coin. On each tail double everything, on a head lose it
all. The norm and expectation stay at one. The almost sure limit is
zero, and there is no L¹ limit.
-/

namespace CantorSpace.DoubleOrNothing
open LocaleLean.Integration SigmaValuation SignedLayer Filter
open scoped LocaleIntegral ENNReal Topology
noncomputable section

def tails (n : ℕ) : RandomOpens := (prefixObservation n).cell (fun _ => false)

theorem tails_anti : Antitone tails :=
  fun _ _ h => random_prefix_le h (fun _ => false)

theorem mass (n : ℕ) : (randomValuation (tails n)).toReal = (2⁻¹ : ℝ) ^ n := by
  change (randomValuation (randomMap (prefixCylinder (fun _ : Fin n => false)).elt)).toReal = _
  rw [randomValuation_map, prefix_probability, ENNReal.toReal_pow, ENNReal.toReal_inv]
  simp

def wealth (n : ℕ) : L¹ₗ randomValuation := (2 : ℝ)^n • event randomValuation (tails n)

theorem value (n : ℕ) (U : RandomOpens) :
    (wealth n).integralOn U = 2^n * (randomValuation (tails n ⊓ U)).toReal := by
  rw [wealth, integralOn_smul, integralOn_event]

theorem one_on {n : ℕ} {U : RandomOpens} (h : tails n ≤ U) : (wealth n).integralOn U = 1 := by
  rw [value, inf_eq_left.mpr h, mass, ← mul_pow, mul_inv_cancel₀ (by norm_num), one_pow]

theorem expectation (n : ℕ) : (wealth n).integral = 1 := one_on le_top

theorem norm_wealth (n : ℕ) : ‖wealth n‖ = 1 := by
  apply le_antisymm
  · rw [wealth, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    refine (mul_le_mul_of_nonneg_left (norm_event_le _) (by positivity : (0 : ℝ) ≤ 2^n)).trans ?_
    rw [mass, ← mul_pow, mul_inv_cancel₀ (by norm_num), one_pow]
  · have h := (wealth n).abs_integralOn_le_norm ⊤
    rwa [one_on le_top, abs_one] at h

theorem fair : coinReports.Martingale wealth := by
  classical
  intro m n h
  let P := prefixObservation m
  let w : P.Index := (fun _ : Fin m => false)
  apply P.unique
  · have e : P.table (fun i => if i = w then (2 : ℝ)^m else 0) = wealth m := by
      rw [Observation.table, Finset.sum_eq_single w]
      · rw [ite_eq_left rfl]; rfl
      · intro i _ hi
        rw [ite_eq_right hi, zero_smul]
      · simp
    rw [← e, Observation.condExp_table]
  intro i
  by_cases e : w = i
  · subst i
    exact (one_on (le_refl (tails m))).trans (one_on (tails_anti h)).symm
  have d : Disjoint (tails m) (P.cell i) := P.disjoint e
  rw [value, value, d.eq_bot, (d.mono_left (tails_anti h)).eq_bot]
  simp

/-- Every fixed cap loses all its mass in the time limit. -/
theorem clipped_limit {K : ℝ} (hk : 0 ≤ K) :
    Tendsto (fun n => (prefixObservation n).capped K (wealth n)) atTop (𝓝 0) := by
  classical
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have ht : Tendsto (fun n : ℕ => K * (2⁻¹ : ℝ)^n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num)).const_mul K
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) ht
  let P := prefixObservation n
  let w : P.Index := (fun _ : Fin n => false)
  change ‖P.capped K (wealth n)‖ ≤ _
  rw [Observation.capped, Observation.norm_table, Finset.sum_eq_single w]
  · rw [← mass n]
    exact mul_le_mul_of_nonneg_right (Observation.abs_clip hk _) (P.weight_pos w).le
  · intro i _ hi
    have d : Disjoint (tails n) (P.cell i) := P.disjoint (Ne.symm hi)
    have e : P.quote (wealth n) i = 0 := by
      rw [Observation.quote, value, d.eq_bot]; simp
    rw [e, Observation.clip_eq (by simpa), abs_zero, zero_mul]
  · simp

theorem almost_sure_zero : coinReports.AlmostUniformly wealth 0 := by
  intro δ hd
  have ht : Tendsto (fun n : ℕ => (2⁻¹ : ℝ)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨N, hn⟩ := (ht.eventually (gt_mem_nhds hd)).exists
  refine ⟨tails N, by rwa [mass], fun t h => ⟨N, fun n en m em i hi => ?_⟩⟩
  have d : Disjoint ((coinReports.atTime m).cell i) (tails n) :=
    ((coinReports.refine em).decides (fun _ => false) i).resolve_left
      (fun e => hi (e.trans (tails_anti en)))
  rw [Observation.quote, Observation.quote, value, d.symm.eq_bot, integralOn_zero]
  simpa using h

theorem half_le_dist (n : ℕ) : 1 / 2 ≤ dist (wealth (n+1)) (wealth n) := by
  have h := (wealth (n+1) - wealth n).abs_integralOn_le_norm (tails (n+1))
  rw [← integralOnL_apply, map_sub, integralOnL_apply, integralOnL_apply, one_on le_rfl,
    value, inf_eq_right.mpr (tails_anti (Nat.le_succ n)), mass, pow_succ, ← mul_assoc,
    ← mul_pow, mul_inv_cancel₀ (by norm_num), one_pow] at h
  rw [dist_eq_norm]
  norm_num at h
  exact h

theorem not_cauchy : ¬ CauchySeq wealth := by
  intro h
  obtain ⟨N, hn⟩ := Metric.cauchySeq_iff'.mp h (1/2) (by norm_num)
  exact (half_le_dist N).not_gt (hn _ (Nat.le_succ N))

theorem not_uniformlyIntegrable : ¬ coinReports.UniformlyIntegrable wealth := by
  intro h
  obtain ⟨_, ht, _⟩ := fair.converges h
  exact not_cauchy ht.cauchySeq

theorem null_divergence : randomValuation.outerSub (coinReports.divergence wealth) = 0 :=
  fair.outerSub_divergence (fun n => (norm_wealth n).le)

end
end CantorSpace.DoubleOrNothing
