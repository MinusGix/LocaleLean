/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.PriceRecovery
import LocaleLean.Integration.InteriorExamples

/-! # Certified prices in the coin game

Quiet forever has a zero certified price but a large limiting price.
A half refund for uncertified wins produces a different table with the
same full-price bets. The supremum rule detects the difference.
-/

open scoped ENNReal
namespace CantorSpace.EventLogic
open LocaleLean.Integration LocaleLean.Integration.Conditioning SigmaValuation
noncomputable section

local instance : IsProbabilityValuation m where
  measure_top := by
    rw [← reports.map.map_top, reports.mass, IsProbabilityValuation.measure_top]

def certified := Bets.quotePrice m reports.observation

theorem certified_tests : Bets.Tests m certified :=
  ⟨Bets.pricing reports.faithful _,
    (Bets.coverage_iff reports.faithful reports.boolean _).mpr
      (reports.closed_dense NoAlarm.random_fitted),
    (Bets.separation_iff reports.faithful _).mpr
      (reports.relative_separation NoAlarm.random_fitted)⟩

theorem quiet_price : certified quietEvent = 0 := by
  change m (reports.interior quietEvent) = 0
  rw [quiet_interior, m.map_bot]

theorem quiet_positive : 0 < m quietEvent := by
  apply pos_of_ne_zero
  intro e
  have h := quiet_mass
  rw [e, ENNReal.toReal_zero] at h
  norm_num at h

/-- Two decreasing approximations of quiet give different limiting prices. -/
theorem quiet_limits :
    0 ∈ Bets.limits certified quietEvent ∧ m quietEvent ∈ Bets.limits certified quietEvent := by
  refine ⟨⟨fun _ => quietEvent, antitone_const, ⟨?_, ?_⟩, ?_⟩,
    (certified_tests.greatest_limit quietEvent).1⟩
  · rintro _ ⟨_, rfl⟩
    exact le_rfl
  · exact fun _ h => h ⟨0, rfl⟩
  · simp [quiet_price]

theorem quiet_recovered : 1 / 2 ≤ (Bets.recover certified quietEvent).toReal := by
  rw [certified_tests.recover_price]
  exact quiet_mass

/-- The last two price tests remain independent under all three pricing rules. -/
theorem trivial_prices :
    let c := Bets.quotePrice m trivialReports
    Bets.Pricing m c ∧ Bets.Separation m c ∧ ¬ Bets.Coverage m c :=
  ⟨Bets.pricing reports.faithful _,
    (Bets.separation_iff reports.faithful _).mpr trivial_separates,
    fun h => trivial_not_dense ((Bets.coverage_iff reports.faithful reports.boolean _).mp h)⟩

theorem streak_prices :
    let c := Bets.quotePrice m streakReports
    Bets.Pricing m c ∧ Bets.Coverage m c ∧ ¬ Bets.Separation m c :=
  ⟨Bets.pricing reports.faithful _,
    (Bets.coverage_iff reports.faithful reports.boolean _).mpr streak_dense,
    fun h => streak_not_separating ((Bets.separation_iff reports.faithful _).mp h)⟩

/-- Pay half for a win and the other half only for a certified win. -/
def halfRefund (A : Events) := (m A + certified A) / 2

theorem refund_full (A : Events) : halfRefund A = m A ↔ certified A = m A := by
  unfold halfRefund
  constructor
  · intro h
    apply (ENNReal.add_right_inj (m.measure_ne_top A)).mp
    exact (ENNReal.add_halves _).symm.trans (congrArg₂ (· + ·) h h)
  · intro h
    rw [h, ENNReal.add_div, ENNReal.add_halves]

theorem refund_portfolio (A D : Events) :
    halfRefund A + halfRefund D ≤ halfRefund (A ⊔ D) + halfRefund (A ⊓ D) := by
  unfold halfRefund
  rw [← ENNReal.add_div, ← ENNReal.add_div, add_add_add_comm, m.modular,
    add_add_add_comm (m (A ⊔ D)) (certified (A ⊔ D))]
  exact ENNReal.div_le_div_right (add_le_add le_rfl (certified_tests.portfolio A D)) _

theorem refund_other_rules :
    halfRefund ⊤ = 1 ∧ Bets.Coverage m halfRefund ∧ Bets.Separation m halfRefund := by
  refine ⟨((refund_full _).mpr
    (certified_tests.sure.trans IsProbabilityValuation.measure_top.symm)).trans
      IsProbabilityValuation.measure_top, ?_⟩
  simp only [Bets.Coverage, Bets.Separation, refund_full]
  exact ⟨certified_tests.coverage, certified_tests.separation⟩

theorem refund_not_best :
    ¬ IsLUB (Bets.offers m halfRefund quietEvent) (halfRefund quietEvent) := by
  intro h
  have eq : Bets.offers m halfRefund quietEvent = Bets.offers m certified quietEvent := by
    ext
    simp only [Bets.offers, Set.mem_ofPred_eq, refund_full]
  rw [eq] at h
  have e := (h.unique (certified_tests.best quietEvent)).trans quiet_price
  rw [halfRefund, quiet_price, add_zero] at e
  exact (ENNReal.div_pos quiet_positive.ne' (by norm_num : (2 : ℝ≥0∞) ≠ ⊤)).ne' e

end
end CantorSpace.EventLogic
