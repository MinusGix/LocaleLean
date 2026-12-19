/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.CountablePrices

/-! # A Boolean event splitting every report of a countable observer

From the countable basis of a price refinement choose a decreasing
sequence of dense opens. The difference between consecutive opens
can be made to meet a prescribed basic report. Ask twice for each
basic report and assign alternate differences to the two outcomes.
-/

open scoped LocaleIntegral ENNReal
namespace CantorSpace.CountablePrices
open LocaleLean.Integration LocaleLean.Integration.Conditioning
open SigmaValuation SigmaCompleteLattice NoAlarm
noncomputable section
variable {ι : Type*} (s : ι → L¹ₗ randomValuation) [Countable ι]

local notation "Y" => Space random_fitted s
local notation "J" => incl random_fitted s
local notation "H" => Hull randomValuation random_fitted

private def Everywhere (R : Y) : Prop := ∀ B : Y, B ≠ ⊥ → B ⊓ R ≠ ⊥

private theorem shrink (A R : Y) (h : Everywhere s R) :
    ∃ S : Y, S ≤ R ∧ Everywhere s S ∧ (A ≠ ⊥ → ¬ A ⊓ R ≤ S) := by
  let m := law random_fitted s
  by_cases ha : A = ⊥
  · exact ⟨R, le_rfl, h, fun ne => (ne ha).elim⟩
  have pos : m (A ⊓ R) ≠ 0 := fun e => h A ha
    ((law_faithful _ _ _ _ bot_le (m.map_bot.trans e.symm)).symm)
  obtain ⟨U, small, dense⟩ := small_dense_alarm s (ENNReal.toReal_pos pos (m.measure_ne_top _))
  refine ⟨R ⊓ base random_fitted s U, inf_le_left, fun B hb => ?_, fun _ le => ?_⟩
  · rw [← inf_assoc]
    exact dense _ (h B hb)
  · rw [← law_base random_fitted s U] at small
    exact small.not_ge (ENNReal.toReal_mono (m.measure_ne_top _)
      (m.mono (le.trans inf_le_right)))

private theorem layers (D : ℕ → Y) :
    ∃ R : ℕ → Y, Antitone R ∧ ∀ n, D (n / 2) ≠ ⊥ →
      ¬ D (n / 2) ⊓ R n ≤ R (n + 1) := by
  let Dense := {V : Y // Everywhere s V}
  have step (n : ℕ) (V : Dense) : ∃ W : Dense,
      W.val ≤ V.val ∧ (D (n / 2) ≠ ⊥ → ¬ D (n / 2) ⊓ V.val ≤ W.val) := by
    obtain ⟨A, le, d, h⟩ := shrink s (D (n / 2)) _ V.property
    exact ⟨⟨A, d⟩, le, h⟩
  choose next h using step
  let R : ℕ → Dense := Nat.rec ⟨⊤, fun B hb => by simpa using hb⟩ next
  exact ⟨fun n => (R n).val, antitone_nat_of_succ_le fun n => (h n (R n)).1,
    fun n => (h n (R n)).2⟩

/-- Both answers meet every nonzero report. The event may depend on the
observer, whose signed prices are fixed before making this choice. -/
theorem split_event :
    ∃ E F : H, IsCompl E F ∧ ∀ A : Y, A ≠ ⊥ → J A ⊓ E ≠ ⊥ ∧ J A ⊓ F ≠ ⊥ := by
  have := hull_boolean (μ := randomValuation) random_fitted
  obtain ⟨D, basis⟩ := exists_basis s
  obtain ⟨R, anti, drop⟩ := layers s D
  choose Q c using fun n => exists_isCompl (J (R (n + 1)))
  let P (n) := J (R n) ⊓ Q n
  have hit (n : ℕ) (A : Y) (le : D (n / 2) ≤ A) (ne : D (n / 2) ≠ ⊥) :
      J A ⊓ P n ≠ ⊥ := by
    intro e
    unfold P at e
    rw [← inf_assoc, ← (J).map_inf] at e
    have a := (c n).le_left_iff.mpr (disjoint_iff.mpr e)
    have b : A ⊓ R n ≤ R (n + 1) := by
      apply inf_eq_left.mp
      apply incl_injective random_fitted s
      rw [SigmaFrameHom.map_inf]
      exact inf_eq_left.mpr a
    exact drop n ne ((inf_le_inf_right _ le).trans b)
  have dis (i j : ℕ) (h : i < j) : Disjoint (P i) (P j) :=
    (c i).disjoint.symm.mono inf_le_right
      (inf_le_left.trans ((J).monotone (anti (Nat.succ_le_of_lt h))))
  let E := σSup fun i => P (2 * i)
  obtain ⟨F, pair⟩ := exists_isCompl E
  have odd (j) : P (2 * j + 1) ≤ F := by
    apply pair.le_right_iff.mpr
    unfold E
    rw [disjoint_iff, SigmaFrame.inf_σSup_eq]
    apply bot_unique
    apply σSup_le
    intro i
    rcases lt_or_gt_of_ne (show 2 * j + 1 ≠ 2 * i by omega) with h | h
    · exact (dis _ _ h).le_bot
    · exact (dis _ _ h).symm.le_bot
  refine ⟨E, F, pair, fun A ha => ?_⟩
  obtain ⟨n, le, ne⟩ := basis A ha
  have a := hit (2 * n) A (by simpa using le) (by simpa using ne)
  have b := hit (2 * n + 1) A (by rwa [show (2 * n + 1) / 2 = n by omega])
    (by rwa [show (2 * n + 1) / 2 = n by omega])
  exact ⟨fun h => a (bot_unique ((inf_le_inf_left _ (le_σSup (fun i => P (2 * i)) n)).trans h.le)),
    fun h => b (bot_unique ((inf_le_inf_left _ (odd n)).trans h.le))⟩

end
end CantorSpace.CountablePrices
