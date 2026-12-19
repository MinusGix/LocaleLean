/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.CommittedHedge
import LocaleLean.Integration.BetExamples

/-! # Dutch books, blocked hedges and the order of play in the coin game -/

open scoped ENNReal
namespace CantorSpace.EventLogic
open LocaleLean.Integration LocaleLean.Integration.Conditioning SigmaValuation
open Bets.Book NoAlarm
noncomputable section

local instance : IsProbabilityValuation m where
  measure_top := by
    rw [← reports.map.map_top, reports.mass, IsProbabilityValuation.measure_top]

theorem coin_game : Bets.Game m certified := Bets.game_iff_tests.mpr certified_tests

/-- With only trivial reports all posted trades are safe and the resale
test passes. The cover challenge fails. -/
theorem trivial_game :
    let c := Bets.quotePrice m trivialReports
    Bets.Defensible m c ∧ Bets.ResaleStrategy m c ∧ ¬ Bets.CoverStrategy m c :=
  ⟨Bets.defensible_iff.mpr trivial_prices.1, Bets.resale_iff.mpr trivial_prices.2.1,
    fun h => trivial_prices.2.2 ((Bets.cover_iff trivial_prices.1).mp h)⟩

/-- The streak reports defeat resale while permitting arbitrarily tight
covers and a defense against all finite posted portfolios. -/
theorem streak_game :
    let c := Bets.quotePrice m streakReports
    Bets.Defensible m c ∧ Bets.CoverStrategy m c ∧ ¬ Bets.ResaleStrategy m c :=
  ⟨Bets.defensible_iff.mpr streak_prices.1,
    (Bets.cover_iff streak_prices.1).mpr streak_prices.2.1,
    fun h => streak_prices.2.2 (Bets.resale_iff.mp h)⟩

/-- The shared challenge used below has positive value, and the first
tail is a full-price claim for the streak menu. -/
theorem first_tail_challenge :
    0 < (m (streak 1)).toReal ∧
    Bets.quotePrice m streakReports (streak 1) = m (streak 1) ∧
    Bets.quotePrice m streakReports ⊥ = m ⊥ ∧ m ⊥ < m (⊥ ⊔ streak 1) := by
  have nz : 0 < m (streak 1) := pos_of_ne_zero fun e =>
    streak_ne_bot 1 (reports.faithful _ _ bot_le (m.map_bot.trans e.symm)).symm
  exact ⟨ENNReal.toReal_pos nz.ne' (m.measure_ne_top _),
    (Bets.full_iff reports.faithful _).mpr ((along_fixed streak_anti _).mpr (.inr ⟨1, le_rfl⟩)),
    (Bets.full_iff reports.faithful _).mpr (bot_unique (streakReports.le _)),
    by rw [m.map_bot, bot_sup_eq]; exact nz⟩

/-- Even if the hedge can be any full-price event, a free first tail
cannot be covered from the trivial menu with cash to spare. -/
theorem trivial_block (C : Events) :
    ¬ Bets.CoverTrade m (Bets.quotePrice m trivialReports) (streak 1) 0 C := by
  rintro ⟨hc, cheap, first⟩
  have full := (Bets.full_iff reports.faithful trivialReports).mp hc
  rcases (trivial_fixed _).mp full with rfl | rfl
  · have eq := (Bets.one_iff reports.faithful _).mp ((funds_iff _ _).mp first)
    exact streak_ne_top (by simpa using eq)
  · rw [IsProbabilityValuation.measure_top, ENNReal.toReal_one] at cheap
    linarith

/-- The first tail adds value to the empty position, yet no pair of
nonzero streak reports can settle the two desks separately. -/
theorem streak_block (C E : Events) (bid : ℝ) :
    ¬ Bets.ResaleTrade m (Bets.quotePrice m streakReports) (streak 1) ⊥ C E bid := by
  intro t
  have cover := (Bets.one_iff reports.faithful _).mp ((funds_iff _ _).mp t.first)
  have nc : C ≠ ⊥ := fun e => streak_ne_top (by simpa [e] using cover)
  have ne : E ≠ ⊥ := by
    intro e
    have h := t.positive.trans t.margin
    simp [e] at h
  have pair := (releases_iff _ _ _).mp t.second
  have disj : E ⊓ C ≤ ⊥ :=
    le_sup_right.trans (reports.faithful _ _ le_sup_left pair.symm).ge
  have fixed := fun A => (Bets.full_iff reports.faithful streakReports (A := A)).trans
    (along_fixed streak_anti A)
  obtain ⟨i, hi⟩ := ((fixed C).mp t.hedge).resolve_left nc
  obtain ⟨j, hj⟩ := ((fixed E).mp t.extension).resolve_left ne
  exact streak_ne_bot (max i j) (bot_unique ((le_inf
    ((streak_anti (le_max_right _ _)).trans hj)
    ((streak_anti (le_max_left _ _)).trans hi)).trans disj))

/-- Short a half-refund quiet claim and buy its ordinary deliverable.
Every legal choice of deliverable gives the same sure profit. -/
theorem refund_book {U : Events} (legal : Bets.Supports m halfRefund quietEvent U) :
    Sure m (fun T => -Bets.matched m halfRefund quietEvent U T) := by
  have fin (A) : halfRefund A ≠ ⊤ :=
    ENNReal.div_ne_top (ENNReal.add_ne_top.mpr ⟨m.measure_ne_top _,
      ne_top_of_le_ne_top (m.measure_ne_top _) (certified_tests.toPricing.discount _)⟩)
      (by norm_num)
  apply (Bets.short_iff fin _ _).mpr
  have full (V) (h : Bets.Evidence m halfRefund V) : certified V = m V := by
    induction h with
    | sure => exact certified_tests.sure.trans IsProbabilityValuation.measure_top.symm
    | full h => exact (refund_full _).mp h
    | both _ _ a b => exact (certified_tests.toPricing.pair a b).2
    | either _ _ a b => exact (certified_tests.toPricing.pair a b).1
  have zero : m U ≤ certified quietEvent :=
    (certified_tests.best _).1 ⟨_, full U legal.1, legal.2, rfl⟩
  refine zero.trans_lt ?_
  rw [halfRefund, quiet_price, add_zero]
  exact ENNReal.div_pos quiet_positive.ne' (by norm_num)

/-- The adaptive game is winnable. Every advance choice for the alarm
admits a counterplay, since quiet has no full-price certificate. -/
theorem alarm_adaptive :
    Bets.ResaleStrategy m certified ∧ ¬ Bets.Committed m certified (reports.map alarm) := by
  have ha : certified (reports.map alarm) = m (reports.map alarm) :=
    (Bets.full_iff reports.faithful reports.observation).mpr
      (reports.interior_eq_iff.mpr ⟨alarm, rfl⟩)
  exact ⟨coin_game.2.2, fun h => quiet_positive.ne
    (quiet_price.symm.trans ((certified_tests.toPricing.committed_iff ha).mp h))⟩

/-- Requesting the continuous alarm price restores advance commitment. -/
theorem alarm_after_price :
    Bets.Committed m
      (Bets.quotePrice m (reports.refine random_fitted alarmPrice).observation)
      (reports.map alarm) := by
  let q := reports.refine random_fitted alarmPrice
  have ha : q.observation.box (reports.map alarm) = reports.map alarm :=
    q.interior_eq_iff.mpr ⟨_, reports.refine_base _ _ _⟩
  have h := Bets.pricing reports.faithful q.observation
  exact (h.committed_iff ((Bets.full_iff reports.faithful q.observation).mpr ha)).mpr
    ((Bets.full_iff reports.faithful q.observation).mpr quiet_after_price)

end
end CantorSpace.EventLogic
