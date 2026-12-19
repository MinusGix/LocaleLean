/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.Representative

/-! # Countably many steps on a disjoint open cover

Within each cell V n, pay c n on U n and zero on W n. The resulting
function has both real cuts even when the heights have no uniform bound.
-/

open scoped LocaleIntegral ENNReal
namespace LocaleLean.Integration
open LowerFunction SigmaCompleteLattice
noncomputable section
variable {X : Type*} [SigmaFrame X]

structure PartitionSteps (X : Type*) [SigmaFrame X] where
  V : ℕ → X
  U : ℕ → X
  W : ℕ → X
  c : ℕ → ℚ
  cover : σSup V = ⊤
  disj : Pairwise (fun i j => Disjoint (V i) (V j))
  split_cell : ∀ n, U n ⊔ W n = V n
  separate : ∀ n, U n ⊓ W n = ⊥

namespace PartitionSteps
variable (s : PartitionSteps X)

def lower : 𝓛₊ X := supSeq fun n => step (s.c n) (s.U n)

theorem test_cell (n : ℕ) {q : ℚ} (hq : 0 ≤ q) :
    s.V n ⊓ s.lower.above q = if q < s.c n then s.U n else ⊥ := by
  have le (i : ℕ) : s.U i ≤ s.V i := le_sup_left.trans (s.split_cell i).le
  rw [lower, supSeq_above, SigmaFrame.inf_σSup_eq]
  apply le_antisymm
  · apply σSup_le
    intro i
    rw [step_above, ite_eq_right (not_lt.mpr hq)]
    by_cases h : n = i
    · subst i
      exact inf_le_right
    split
    · exact (inf_le_inf_left _ (le i)).trans ((s.disj h).eq_bot.le.trans bot_le)
    · rw [inf_bot_eq]; exact bot_le
  · refine le_trans ?_ (le_σSup (fun i => s.V n ⊓ (step (s.c i) (s.U i)).above q) n)
    rw [step_above, ite_eq_right (not_lt.mpr hq)]
    split
    · rw [inf_eq_right.mpr (le n)]
    · exact bot_le

theorem separated : s.lower.SeparatedCuts := by
  intro p q hpq
  by_cases hp : p < 0
  · exact ⟨⊥, inf_bot_eq _, by rw [negative _ _ hp, top_sup_eq]⟩
  have hq := (le_of_not_gt hp).trans hpq.le
  let B (n : ℕ) := if q < s.c n then s.W n else s.V n
  refine ⟨σSup B, ?_, top_unique ?_⟩
  · apply bot_unique
    rw [SigmaFrame.inf_σSup_eq]
    apply σSup_le
    intro n
    dsimp only [B]
    split
    next e =>
      have hw : s.W n ≤ s.V n := le_sup_right.trans (s.split_cell n).le
      rw [inf_comm, ← inf_eq_right.mpr hw, inf_right_comm, s.test_cell n hq,
        ite_eq_left e, s.separate]
    next e => rw [inf_comm, s.test_cell n hq, ite_eq_right e]
  · rw [← s.cover]
    apply σSup_le
    intro n
    refine le_trans ?_ (sup_le_sup (s.lower.antitone hpq.le) (le_σSup B n))
    dsimp only [B]
    split
    next e =>
      have he := s.test_cell n hq
      rw [ite_eq_left e] at he
      exact (s.split_cell n).ge.trans (sup_le_sup (he.ge.trans inf_le_right) le_rfl)
    · exact le_sup_right

theorem bounded : s.lower.LocallyBounded := by
  let B (m : ℕ) := σSup fun i => if s.c i ≤ m then s.V i else ⊥
  refine ⟨B, top_unique ?_, fun m => bot_unique ?_⟩
  · rw [← s.cover]
    apply σSup_le
    intro n
    obtain ⟨m, hm⟩ := exists_nat_gt (s.c n)
    refine le_trans ?_ (le_σSup B m)
    have e := le_σSup (fun i => if s.c i ≤ (m : ℚ) then s.V i else ⊥) n
    rwa [ite_eq_left hm.le] at e
  · dsimp only [B]
    rw [SigmaFrame.inf_σSup_eq]
    apply σSup_le
    intro i
    split
    next h => rw [inf_comm, s.test_cell i (Nat.cast_nonneg _), ite_eq_right (not_lt.mpr h)]
    · rw [inf_bot_eq]

theorem continuous : ∃ F : NonnegFunction X, F.toLower = s.lower :=
  (exists_toLower_iff _).mpr ⟨s.separated, s.bounded⟩

theorem integral (μ : SigmaValuation X) :
    (∫ₗ s.lower ∂μ) = ∑' n, ENNReal.ofReal (s.c n : ℝ) * μ (s.U n) := by
  rw [← layerValuation_top, ← s.cover, SigmaValuation.countably_additive _ s.disj]
  apply tsum_congr
  intro n
  apply Horizontal.area_rectangle
  intro q hq
  rw [SigmaValuation.restrict_apply, s.test_cell n hq]
  split <;> simp

end PartitionSteps
end
end LocaleLean.Integration
