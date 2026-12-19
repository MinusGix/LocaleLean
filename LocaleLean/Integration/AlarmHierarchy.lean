/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.SelectiveConditioning
import LocaleLean.Integration.NoAlarmConditioning

/-! # A strict hierarchy of selective requests on random Cantor space

In the cell where the first head follows n tails, ring a local alarm when
the rare-block average exceeds 2^(n+2). It is dense in its cell but costs
at most half of the cell mass. Distinct cells allow independent choices of
which complements to adjoin.
-/

open scoped LocaleIntegral ENNReal
namespace CantorSpace.RareBlocks
open LocaleLean.Integration LocaleLean.Integration.Conditioning
open SigmaValuation NoAlarm
noncomputable section

def localAlarm (n : ℕ) : RandomOpens :=
  cell n ⊓ average.above (↑(2 ^ (n + 2) : ℕ))

theorem localAlarm_mass (n : ℕ) :
    2 * (randomValuation (localAlarm n)).toReal ≤ (randomValuation (cell n)).toReal := by
  have e := layerIntegral_markov randomValuation average (↑(2 ^ (n + 2) : ℕ))
  rw [average_integral] at e
  have r := ENNReal.toReal_mono ENNReal.one_ne_top
    ((mul_le_mul_right (randomValuation.mono (show localAlarm n ≤ _ from inf_le_right)) _).trans e)
  norm_num [ENNReal.toReal_mul] at r
  rw [cell, randomValuation_map, firstHeads_probability]
  norm_num
  rw [div_pow, one_pow, le_div_iff₀ (by positivity)]
  convert r using 1
  rw [pow_succ (2 : ℝ) (n + 1)]
  ring

theorem localAlarms : LocalAlarms cell localAlarm where
  inside _ := inf_le_left
  proper n := by
    intro e
    have h := localAlarm_mass n
    rw [e] at h
    have pos : 0 < (randomValuation (cell n)).toReal := by
      rw [cell, randomValuation_map, firstHeads_probability]
      norm_num
    linarith
  dense n V hV hd := by
    apply dense_tail (2 ^ (n + 2))
    rwa [localAlarm, inf_comm (cell n), inf_assoc, inf_eq_right.mpr hV] at hd
  separate i j h := by
    apply bot_unique
    refine (inf_le_inf_right _ (show localAlarm i ≤ cell i from inf_le_left)).trans ?_
    rw [cell, cell, ← randomMap.map_inf, (firstHeads_disjoint h).eq_bot, randomMap.map_bot]

/-- Exactly the requested local alarms become decidable. -/
theorem localAlarm_decided (S : Set ℕ) (n : ℕ) :
    IsComplemented (base random_fitted (requests randomValuation localAlarm S)
      (localAlarm n)) ↔ n ∈ S :=
  localAlarms.decides_iff random_fitted randomValuation_faithful S n

/-- The partial refinements contain a copy of the powerset order. -/
theorem tests_order (S T : Set ℕ) :
    tests randomValuation random_fitted localAlarm S ⊆
      tests randomValuation random_fitted localAlarm T ↔ S ⊆ T :=
  localAlarms.tests_subset_iff random_fitted randomValuation_faithful S T

theorem strict_chain :
    StrictMono (fun n : ℕ => tests randomValuation random_fitted localAlarm (Set.Iio n)) := by
  intro m n h
  refine ⟨(tests_order _ _).mpr (Set.Iio_subset_Iio h.le), fun le => ?_⟩
  exact (lt_irrefl m) ((tests_order _ _).mp le (show m ∈ Set.Iio n from h))

/-- At the next single-event refinement, the test for a quiet cell is genuinely new. -/
theorem fresh_complement (S : Set ℕ) {n : ℕ} (hn : n ∉ S) :
    let s := requests randomValuation localAlarm S
    let U := base random_fitted s (localAlarm n)
    let fit := fitted random_fitted s
    let p := oneEvent (law random_fitted s) U
    ¬ ∃ A, base fit p A = readout fit p () (Reals.lowerRay (1/2)) := by
  intro s U fit p
  rintro ⟨A, ha⟩
  apply hn
  apply (localAlarm_decided S n).mp
  have inj := base_injective fit p (law_faithful random_fitted s)
  have c : IsCompl (base fit p U) (readout fit p () (Reals.lowerRay (1/2))) :=
    new_complement _ _ _
  refine ⟨A, disjoint_iff.mpr (inj ?_), codisjoint_iff.mpr (inj ?_)⟩
  · rw [map_inf, ha, c.inf_eq_bot, SigmaFrameHom.map_bot]
  · rw [SigmaFrameHom.map_sup, ha, c.sup_eq_top, SigmaFrameHom.map_top]

/-- In contrast, the full refinement changes this faithful base exactly once. -/
theorem full_once :
    ¬ Function.Surjective (step randomValuation random_fitted) ∧
      Function.Bijective (step (fullLaw randomValuation random_fitted)
        (full_fitted randomValuation random_fitted)) := by
  refine ⟨fun h => ?_, idempotent randomValuation random_fitted⟩
  have b := (step_bijective_iff random_fitted).mp
    ⟨base_injective random_fitted _ randomValuation_faithful, h⟩
  exact no_complement (b.2.exists_isCompl alarm)

end
end CantorSpace.RareBlocks
