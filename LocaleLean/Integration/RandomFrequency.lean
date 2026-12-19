/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/

import LocaleLean.Integration.SingularCoins
import LocaleLean.Integration.NullPieces
import LocaleLean.Integration.NoAlarmConditioning

/-! # The strong law on the random fair-coin locale

Success recurs everywhere. A dense null sublocale also sees deviations
arbitrarily late. One bounded extra price turns the strong law into
local uniform convergence on a clopen cover.
-/

open TopologicalSpace SigmaCompleteLattice SigmaValuation
open SigmaSublocale (openSub)
open scoped LocaleIntegral unitInterval
namespace CantorSpace.Frequency
open LocaleLean.Integration TailLaw Conditioning NoAlarm
noncomputable section

variable {ε : ℝ}

/-- Every tail contains an empirical frequency within ε of one half. -/
theorem fair_cover (he : 0 < ε) (N : ℕ) :
    (σSup fun i => randomMap (near (1/2) ε (i + N))) = ⊤ := by
  rw [← SigmaFrameHom.map_σSup]
  apply randomValuation_faithful _ _ le_top
  rw [randomValuation_map, IsProbabilityValuation.measure_top, ← fair_bias]
  exact full_near fairCoin he N

/-- A dense open stays dense on the random quotient because it
reflects the zero open. -/
theorem dense_map {U : Opens (ℕ → Bool)} (h : IsDense (openSub U)) :
    IsDense (openSub (randomMap U)) := by
  intro A
  induction A using SigmaSublocale.Quotient.inductionOn
  rename_i V
  change ⊥ ⊓ randomMap U = randomMap V ⊓ randomMap U → randomMap V = ⊥
  rw [bot_inf_eq, ← SigmaFrameHom.map_inf]
  intro e
  have v : V ⊓ U = ⊥ := by
    apply full_support fairCoin (fun b => by rw [fairCoin_singleton]; simp)
    change cantorValuation _ = _
    rw [← randomValuation_map, ← e, SigmaValuation.map_bot]
  have z : V = ⊥ := h V (by change ⊥ ⊓ U = V ⊓ U; rw [bot_inf_eq, v])
  rw [z, SigmaFrameHom.map_bot]

/-- On one and the same dense part, every interior bias is approached
at arbitrarily late times and at every precision. -/
theorem all_biases (p : I) (lo : 0 < (p : ℝ)) (hi : (p : ℝ) < 1)
    (he : 0 < ε) (N : ℕ) :
    densestSub ≤ openSub (randomMap (after (near p ε) N)) :=
  le_densestSub (dense_map (IsDense.mono ((dense_part_near p lo hi he).trans
    (SigmaSublocale.iInf_le _ N)) densestSub_isDense))

/-- Some later empirical frequency is off by more than 1/(k+1). -/
def lateError (k n : ℕ) : RandomOpens :=
  randomMap (after (far (1/2) (1 / (k + 1 : ℝ))) n)

theorem errors_antitone (k : ℕ) : Antitone (lateError k) :=
  fun _ _ h => randomMap.monotone (after_antitone _ h)

theorem errors_null : randomValuation.outerSub (exception lateError) = 0 := by
  apply outerSub_iSup_null
  intro k
  unfold lateError
  rw [← fair_bias]
  exact far_null_of_map fairCoin randomValuation random_fitted randomMap
    randomValuation_map (by positivity)

/-- Even the quarter-unit deviation alone occurs arbitrarily late
on a dense sublocale. -/
theorem errors_dense : IsDense (exception lateError) := by
  apply IsDense.mono (SigmaSublocale.le_iSup _ 3)
  apply IsDense.mono _ densestSub_isDense
  apply SigmaSublocale.le_iInf
  intro n
  let p : I := ⟨1 / 8, by constructor <;> norm_num⟩
  refine (all_biases p (by norm_num [p]) (by norm_num [p])
    (ε := 1 / 16) (by norm_num) n).trans (SigmaSublocale.openSub_mono (randomMap.monotone ?_))
  apply σSup_le
  intro i
  exact le_trans (near_le_far (p := (1/2)) (ε := 1 / ((3 : ℕ) + 1 : ℝ))
      (by norm_num [p]) _)
    (le_σSup (fun j => far (1/2) (1 / ((3 : ℕ) + 1 : ℝ)) (j+n)) i)

theorem errors_nonempty : exception lateError ≠ ⊥ := by
  intro e
  have h := errors_dense
  rw [e] at h
  exact top_ne_bot (h ⊤ trivial)

/-- Each patch certifies a deadline for every positive real tolerance.
The cost of missing patch i is less than 1/(i+1). -/
theorem strong_law_local :
    ∃ (f : 𝓛₊ RandomOpens) (hf : f ≤ 1) (U : ℕ → RandomOpens)
      (W : ℕ → Space random_fitted (boundedPrice randomValuation f hf)),
      let b := base random_fitted (boundedPrice randomValuation f hf)
      Monotone W ∧ σSup W = ⊤ ∧ SigmaSublocale.pullback b (exception lateError) = ⊥ ∧
        ∀ i, IsCompl (b (U i)) (W i) ∧ (randomValuation (U i)).toReal < 1 / (i + 1 : ℝ) ∧
          ∀ ε : ℝ, 0 < ε → ∃ N, ∀ n ≥ N, W i ≤ b (randomMap (near (1/2) ε n)) := by
  obtain ⟨f, hf, U, W, _, mono, cov, good⟩ :=
    (null_iff_deadlines random_fitted errors_antitone).mp errors_null
  let b := base random_fitted (boundedPrice randomValuation f hf)
  refine ⟨f, hf, U, W, mono, cov, remove_of_cover cov (fun i => (good i).2.2),
    fun i => ⟨(good i).1, (good i).2.1, ?_⟩⟩
  intro ε he
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt he
  obtain ⟨N, hn⟩ := (good i).2.2 k
  refine ⟨N, fun n h => ?_⟩
  have c : lateError k N ⊔ randomMap (near (1/2) ε n) = ⊤ := by
    unfold lateError
    rw [← SigmaFrameHom.map_sup]
    suffices after (far (1/2) (1 / (k + 1 : ℝ))) N ⊔ near (1/2) ε n = ⊤ by
      rw [this, SigmaFrameHom.map_top]
    apply top_unique
    intro x _
    rcases lt_or_ge |frequency n x - 1/2| ε with a | a
    · exact Or.inr a
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h
    exact Or.inl (mem_after.mpr ⟨j, by rw [add_comm j]; exact hk.trans_le a⟩)
  have d : b (lateError k N) ⊔ b (randomMap (near (1/2) ε n)) = ⊤ := by
    rw [← SigmaFrameHom.map_sup, c, SigmaFrameHom.map_top]
  change W i ≤ b _
  calc
    W i = (b (lateError k N) ⊔ b (randomMap (near (1/2) ε n))) ⊓ W i := by rw [d, top_inf_eq]
    _ ≤ _ := by rw [inf_sup_right, hn, bot_sup_eq]; exact inf_le_left

end
end CantorSpace.Frequency
