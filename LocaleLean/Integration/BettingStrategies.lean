/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.CertificateMarket
import LocaleLean.Integration.HedgeSettlement
import LocaleLean.Integration.PriceRecovery

/-! # A betting characterization of fitted random locales

Posted prices must be defensible. Against a challenger who changes a
price, the trader must also be able to lock in a gain in each of two
restricted markets. The games have different quantifier orders.
-/

open scoped ENNReal
namespace LocaleLean.Integration.Conditioning.Bets
open SigmaValuation Book
noncomputable section
universe u
variable {B : Type u} [SigmaFrame B] {p : SigmaValuation B}
  [IsProbabilityValuation p] {c : B → ℝ≥0∞}

/-- Buy A for the challenger's ask and buy a full-price C. Fund one bond
at settlement while keeping a positive amount of the initial loan. -/
def CoverTrade (p : SigmaValuation B) [IsProbabilityValuation p] (c : B → ℝ≥0∞)
    (A : B) (ask : ℝ) (C : B) : Prop :=
  c C = p C ∧ ask + (p C).toReal < 1 ∧ Funds p A C

def CoverStrategy (p : SigmaValuation B) [IsProbabilityValuation p] (c : B → ℝ≥0∞) : Prop :=
  ∃ hedge : B → ℝ → B, ∀ A ask, 0 ≤ ask → ask < (p A).toReal →
    CoverTrade p c A ask (hedge A ask)

def coverNet (p : SigmaValuation B) [IsProbabilityValuation p] (A C : B)
    (ask : ℝ) (T : Events p) : ℝ :=
  pay p (ticket p A) T + pay p (ticket p C) T - (ask + (p C).toReal) * cash p T

theorem CoverTrade.sure {A C : B} {ask} (h : CoverTrade p c A ask C) :
    Sure p (coverNet p A C ask) := by
  refine ⟨_, sub_pos.mpr h.2.1, fun T => ?_⟩
  unfold coverNet
  linarith [h.2.2 T]

/-- Only the two positions A and C are needed, even for an arbitrarily
small underquote. No separation hypothesis occurs in this proof. -/
theorem Pricing.cover_trade [hc : ComplementedLattice B] (h : Pricing p c)
    (cov : Coverage p c) (A : B) (ask : ℝ) (lt : ask < (p A).toReal) :
    ∃ C, CoverTrade p c A ask C := by
  let _ : BooleanAlgebra B := DistribLattice.booleanAlgebraOfComplemented _
  obtain ⟨f, anti, glb, full⟩ := h.tighten cov Aᶜ
  have price : p Aᶜ + p A = 1 := by
    rw [← p.map_sup_of_disjoint isCompl_compl.symm.inf_eq_bot, isCompl_compl.symm.sup_eq_top,
      IsProbabilityValuation.measure_top]
  have r := congrArg ENNReal.toReal price
  rw [ENNReal.toReal_add (p.measure_ne_top _) (p.measure_ne_top _), ENNReal.toReal_one] at r
  have small : (⨅ n, p (f n)) < ENNReal.ofReal (1 - ask) := by
    rw [decreasing_limit p anti glb, ENNReal.lt_ofReal_iff_toReal_lt (p.measure_ne_top _)]
    linarith
  obtain ⟨n, cheap⟩ := iInf_lt_iff.mp small
  have sub : Aᶜ ≤ f n := glb.1 (Set.mem_range_self n)
  have all : A ⊔ f n = ⊤ := top_unique (sup_compl_eq_top.ge.trans (sup_le_sup le_rfl sub))
  exact ⟨f n, full n, by linarith [ENNReal.toReal_lt_of_lt_ofReal cheap],
    funds_of_cover (by rw [all, IsProbabilityValuation.measure_top])⟩

/-- At the ordinary price or above, no such cover can leave a margin. -/
theorem CoverTrade.underquote {A C : B} {ask} (h : CoverTrade p c A ask C) :
    ask < (p A).toReal := by
  have t := h.2.2 ⊤
  simp only [cash_top, pay_top] at t
  change 1 ≤ (p A).toReal + (p C).toReal at t
  linarith [h.2.1]

theorem cover_iff [ComplementedLattice B] (h : Pricing p c) :
    CoverStrategy p c ↔ Coverage p c := by
  constructor
  · rintro ⟨hedge, win⟩ A pos
    obtain ⟨full, cheap, solvent⟩ :=
      win A 0 le_rfl (ENNReal.toReal_pos pos.ne' (p.measure_ne_top _))
    refine ⟨_, full, ?_, (funds_iff _ _).mp solvent⟩
    rw [← ENNReal.toReal_lt_toReal (p.measure_ne_top _) ENNReal.one_ne_top, ENNReal.toReal_one]
    simpa using cheap
  intro cov
  have answer (A : B) (ask : ℝ) : ∃ C, 0 ≤ ask → ask < (p A).toReal → CoverTrade p c A ask C := by
    by_cases lt : ask < (p A).toReal
    · obtain ⟨C, win⟩ := h.cover_trade cov A ask lt
      exact ⟨C, fun _ _ => win⟩
    exact ⟨⊤, fun _ bad => (lt bad).elim⟩
  choose hedge win using answer
  exact ⟨hedge, win⟩

/-- The trader names a strictly positive bid. A hedge C must transfer
the risk through a bond between two separately solvent desks. The second
desk buys D and sells D ∨ E. -/
structure ResaleTrade (p : SigmaValuation B) [IsProbabilityValuation p]
    (c : B → ℝ≥0∞) (A D C E : B) (bid : ℝ) : Prop where
  hedge : c C = p C
  extension : c E = p E
  positive : 0 < bid
  margin : bid < (p (D ⊔ E)).toReal - (p D).toReal
  first : Funds p A C
  second : Releases p D C E

theorem ResaleTrade.sure {A D C E : B} {bid} (h : ResaleTrade p c A D C E bid) :
    Sure p (resaleNet p A D E bid) :=
  resale_sure h.first h.second h.margin

def ResaleStrategy (p : SigmaValuation B) [IsProbabilityValuation p] (c : B → ℝ≥0∞) : Prop :=
  ∃ plan : B → B → B × B × ℝ, ∀ A D,
    c A = p A → c D = p D → p D < p (D ⊔ A) →
      ResaleTrade p c A D (plan A D).1 (plan A D).2.1 (plan A D).2.2

theorem resale_iff [ComplementedLattice B] :
    ResaleStrategy p c ↔ Separation p c := by
  constructor
  · rintro ⟨plan, win⟩ A D ha hd lt
    have h := win A D ha hd lt
    refine ⟨_, _, h.hedge, h.extension, (funds_iff _ _).mp h.first, ?_,
      (releases_iff _ _ _).mp h.second⟩
    rw [← ENNReal.toReal_lt_toReal (p.measure_ne_top _) (p.measure_ne_top _)]
    exact sub_pos.mp (h.positive.trans h.margin)
  intro sep
  have answer (A D : B) : ∃ t : B × B × ℝ,
      c A = p A → c D = p D → p D < p (D ⊔ A) →
        ResaleTrade p c A D t.1 t.2.1 t.2.2 := by
    by_cases legal : c A = p A ∧ c D = p D ∧ p D < p (D ⊔ A)
    · obtain ⟨C, E, hc, he, eq, le, sub⟩ := sep _ _ legal.1 legal.2.1 legal.2.2
      have pos := (ENNReal.toReal_lt_toReal (p.measure_ne_top _) (p.measure_ne_top _)).mpr le
      let gap := (p (D ⊔ E)).toReal - (p D).toReal
      have gap_pos : 0 < gap := sub_pos.mpr pos
      exact ⟨(C, E, gap / 2), fun _ _ _ => ⟨hc, he, half_pos gap_pos, half_lt_self gap_pos,
        funds_of_cover eq, (releases_iff _ _ _).mpr sub⟩⟩
    exact ⟨(⊤, ⊥, 0), fun a d l => (legal ⟨a, d, l⟩).elim⟩
  choose plan win using answer
  exact ⟨plan, win⟩

/-- The strategy criterion. The first clause is a no-arbitrage condition
at posted prices. The two positive clauses concern counterfactual offers. -/
def Game (p : SigmaValuation B) [IsProbabilityValuation p] (c : B → ℝ≥0∞) : Prop :=
  DealerStrategy p c ∧ CoverStrategy p c ∧ ResaleStrategy p c

theorem game_iff_tests [ComplementedLattice B] : Game p c ↔ Tests p c := by
  rw [Game, dealer_iff, resale_iff]
  exact ⟨fun ⟨h, cov, sep⟩ => ⟨h, (cover_iff h).mp cov, sep⟩,
    fun h => ⟨h.toPricing, (cover_iff h.toPricing).mpr h.coverage, h.separation⟩⟩

theorem Game.discount_iff (h : Game p c) (A : B) {ask : ℝ} (pos : 0 ≤ ask) :
    (∃ C, CoverTrade p c A ask C) ↔ ask < (p A).toReal := by
  obtain ⟨hedge, win⟩ := h.2.1
  exact ⟨fun ⟨_, t⟩ => t.underquote, fun lt => ⟨_, win A ask pos lt⟩⟩

theorem game_iff [hc : ComplementedLattice B] : Game p c ↔ Realized p c :=
  game_iff_tests.trans (numerical_iff hc)

end
end LocaleLean.Integration.Conditioning.Bets
