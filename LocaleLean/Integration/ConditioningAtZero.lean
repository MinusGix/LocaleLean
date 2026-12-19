/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/

import LocaleLean.Integration.TailLaws
import LocaleLean.Integration.NullCantor
import LocaleLean.Integration.NoAlarmConditioning

/-! # Opposite conditional prices along the same null limit

Fix a decreasing sequence of dense opens of vanishing mass. For any
sequence of nonempty target reports there is a cofinal decreasing
sequence of neighborhoods of the very same sublocale, on which the
conditional probability of the stage's target tends to one.
-/

open scoped LocaleIntegral ENNReal Topology
open SigmaValuation Filter
open SigmaSublocale (openSub IsFitted)
namespace LocaleLean.Integration.AtZero
noncomputable section
variable {X : Type*} [SigmaFrame X] {μ : SigmaValuation X} [IsFiniteValuation μ]

def price (μ : SigmaValuation X) (W V : X) : ℝ := (μ (V ⊓ W)).toReal / (μ V).toReal

/-- These positive-mass reports generate the same neighborhood filter
as U. In particular every old stage is eventually refined. -/
structure Approach (μ : SigmaValuation X) (U V : ℕ → X) : Prop where
  anti : Antitone V
  pos : ∀ n, 0 < (μ (V n)).toReal
  inside : ∀ n, V n ≤ U n
  contains : ∀ n, ∃ i, U i ≤ V n

variable {U V : ℕ → X}

omit [IsFiniteValuation μ] in
theorem Approach.same_limit (h : Approach μ U V) :
    (SigmaSublocale.iInf fun n => openSub (V n)) =
      SigmaSublocale.iInf fun n => openSub (U n) := by
  apply le_antisymm
  · apply SigmaSublocale.le_iInf
    exact fun n => (SigmaSublocale.iInf_le _ n).trans (SigmaSublocale.openSub_mono (h.inside n))
  · apply SigmaSublocale.le_iInf
    intro n
    obtain ⟨i, hi⟩ := h.contains n
    exact (SigmaSublocale.iInf_le _ i).trans (SigmaSublocale.openSub_mono hi)

theorem price_le_one (μ : SigmaValuation X) [IsFiniteValuation μ] (W : X) {A : X}
    (pos : 0 < (μ A).toReal) : price μ W A ≤ 1 := by
  rw [price, div_le_iff₀ pos, one_mul]
  exact ENNReal.toReal_mono (μ.measure_ne_top _) (μ.mono inf_le_left)

/-- The targets may vary arbitrarily with time. Only compatibility
with every old stage is required. -/
theorem steer (fit : IsFitted X) (anti : Antitone U)
    (null : μ.outerSub (SigmaSublocale.iInf fun n => openSub (U n)) = 0)
    (W : ℕ → X) (hit : ∀ n j, 0 < (μ (U j ⊓ W n)).toReal) :
    ∃ V, Approach μ U V ∧ (∀ n : ℕ, 1 - 1 / (n + 1 : ℝ) < price μ (W n) (V n)) ∧
      Tendsto (fun n => price μ (W n) (V n)) atTop (𝓝 1) := by
  rw [TailLaw.mass_decreasing μ fit anti] at null
  let r (n : ℕ) : ℝ := 1 / (n + 1 : ℝ)
  have rp (n) : 0 < r n := by unfold r; positivity
  have step (n j : ℕ) : ∃ k, j ≤ k ∧ (μ (U k)).toReal < r n * (μ (U j ⊓ W n)).toReal := by
    have lt : (⨅ i, μ (U i)) < ENNReal.ofReal (r n * (μ (U j ⊓ W n)).toReal) := by
      rw [null]
      exact ENNReal.ofReal_pos.mpr (mul_pos (rp n) (hit n j))
    obtain ⟨i, hi⟩ := iInf_lt_iff.mp lt
    exact ⟨max i j, le_max_right _ _, ENNReal.toReal_lt_of_lt_ofReal
      ((μ.mono (anti (le_max_left _ _))).trans_lt hi)⟩
  choose next spec using step
  let d : ℕ → ℕ := Nat.rec 0 (fun n j => next n j + 1)
  have ge (n) : n ≤ d n := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih => exact Nat.succ_le_succ (ih.trans (spec n (d n)).1)
  let V (n) := (U (d n) ⊓ W n) ⊔ U (next n (d n))
  have sub (n) : V n ≤ U (d n) := sup_le inf_le_left (anti (spec n (d n)).1)
  have inV (n) : U (d (n + 1)) ≤ V n :=
    (anti (Nat.le_succ (next n (d n)))).trans le_sup_right
  have le (n) := ENNReal.toReal_mono (μ.measure_ne_top (V n))
    (μ.mono (show U (d n) ⊓ W n ≤ V n from le_sup_left))
  have pos (n) := (hit n (d n)).trans_le (le n)
  have bound (n) : 1 - r n < price μ (W n) (V n) := by
    have a := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
      ⟨μ.measure_ne_top _, μ.measure_ne_top _⟩) (μ.map_sup (U (d n) ⊓ W n) (U (next n (d n))))
    rw [ENNReal.toReal_add (μ.measure_ne_top _) (μ.measure_ne_top _)] at a
    have b := ENNReal.toReal_mono (μ.measure_ne_top (V n ⊓ W n))
      (μ.mono (show U (d n) ⊓ W n ≤ V n ⊓ W n from le_inf le_sup_left inf_le_right))
    have c := (spec n (d n)).2.trans_le (mul_le_mul_of_nonneg_left (le n) (rp n).le)
    rw [price, lt_div_iff₀ (pos n), sub_mul, one_mul]
    unfold V at *
    linarith only [a, b, c]
  refine ⟨V, ⟨antitone_nat_of_succ_le fun n => (sub (n + 1)).trans (inV n), pos,
    fun n => (sub n).trans (anti (ge n)), fun n => ⟨_, inV n⟩⟩, bound, ?_⟩
  have lim : Tendsto (fun n => 1 - r n) atTop (𝓝 1) := by
    simpa [r] using (tendsto_const_nhds (x := (1 : ℝ))).sub
      tendsto_one_div_add_atTop_nhds_zero_nat
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le lim tendsto_const_nhds
    (fun n => (bound n).le) (fun n => price_le_one μ _ (pos n))

theorem price_add (μ : SigmaValuation X) [IsFiniteValuation μ] (A : Clopen X) {V : X}
    (pos : 0 < (μ V).toReal) :
    price μ A.elt V + price μ A.compl V = 1 := by
  have e := μ.map_sup_of_Disjoint (A.isCompl'.disjoint.mono
    (inf_le_right : V ⊓ A.elt ≤ A.elt) (inf_le_right : V ⊓ A.compl ≤ A.compl))
  rw [← inf_sup_left, A.isCompl'.sup_eq_top, inf_top_eq] at e
  rw [price, price, ← add_div, ← ENNReal.toReal_add (μ.measure_ne_top _) (μ.measure_ne_top _),
    ← e, div_self pos.ne']

/-- The same shrinking reports up to cofinality can give extreme
opposite answers about a fixed decidable bet. -/
theorem opposites (fit : IsFitted X) (anti : Antitone U)
    (null : μ.outerSub (SigmaSublocale.iInf fun n => openSub (U n)) = 0)
    (A : Clopen X) (yes : ∀ j, 0 < (μ (U j ⊓ A.elt)).toReal)
    (no : ∀ j, 0 < (μ (U j ⊓ A.compl)).toReal) :
    ∃ V W, Approach μ U V ∧ Approach μ U W ∧
      Tendsto (fun n => price μ A.elt (V n)) atTop (𝓝 0) ∧
      Tendsto (fun n => price μ A.elt (W n)) atTop (𝓝 1) := by
  obtain ⟨V, hv, _, lv⟩ := steer fit anti null (fun _ => A.compl) (fun _ => no)
  obtain ⟨W, hw, _, lw⟩ := steer fit anti null (fun _ => A.elt) (fun _ => yes)
  refine ⟨V, W, hv, hw, ?_, lw⟩
  have eq : (fun n => price μ A.elt (V n)) =
      fun n => 1 - price μ A.compl (V n) := funext fun n =>
    eq_sub_of_add_eq (price_add μ A (hv.pos n))
  rw [eq]
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub lv

end
end LocaleLean.Integration.AtZero

namespace CantorSpace.RareBlocks
open LocaleLean.Integration AtZero
noncomputable section

def neighborhoods (n : ℕ) := average.above n

theorem hit (A : RandomOpens) (ne : A ≠ ⊥) (j : ℕ) :
    0 < (randomValuation (neighborhoods j ⊓ A)).toReal := by
  refine ENNReal.toReal_pos (fun e => ?_) (randomValuation.measure_ne_top _)
  exact ne (dense_tail j A ((randomValuation_faithful _ _ bot_le
    (randomValuation.map_bot.trans e.symm)).symm))

/-- This applies to any nontrivial finite-prefix bet on the dense
nonempty null sublocale of the rare-block game. -/
theorem opposite_prices (A : Clopen RandomOpens) (yes : A.elt ≠ ⊥) (no : A.compl ≠ ⊥) :
    ∃ V W, Approach randomValuation neighborhoods V ∧ Approach randomValuation neighborhoods W ∧
      (SigmaSublocale.iInf fun n => openSub (V n)) = infiniteLocus average ∧
      (SigmaSublocale.iInf fun n => openSub (W n)) = infiniteLocus average ∧
      Tendsto (fun n => price randomValuation A.elt (V n)) atTop (𝓝 0) ∧
      Tendsto (fun n => price randomValuation A.elt (W n)) atTop (𝓝 1) := by
  have anti : Antitone neighborhoods := fun _ _ h => average.antitone (Nat.cast_le.mpr h)
  obtain ⟨V, W, hv, hw, a, b⟩ := opposites NoAlarm.random_fitted anti missed_by_cover.2.2.1 A
    (hit A.elt yes) (hit A.compl no)
  exact ⟨_, _, hv, hw, hv.same_limit, hw.same_limit, a, b⟩

end
end CantorSpace.RareBlocks
