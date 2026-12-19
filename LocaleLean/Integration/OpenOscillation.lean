/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/

import LocaleLean.Integration.PriceSwings
import LocaleLean.Integration.DenseLimits

/-! # One cheap open bet with arbitrarily large swings

Every decreasing sequence of positive reports of vanishing mass admits
a fixed open bet of arbitrarily small original cost with limsup price
one and prices below a prescribed tolerance arbitrarily late. The bet
may depend on the sequence and on the tolerance. We show why the latter
dependence is essential even if every prefix price is fair.
-/

open scoped ENNReal Topology
namespace LocaleLean.Integration.AtZero
open SigmaCompleteLattice SigmaValuation Filter
open SigmaSublocale (openSub IsFitted)
noncomputable section
variable {X : Type*} [SigmaFrame X] {μ : SigmaValuation X} [IsFiniteValuation μ]
  {ν : SigmaValuation X} [IsProbabilityValuation ν] {U V : ℕ → X}

/-- The open accumulated so far, a report bounding future additions,
and some room below the low-price threshold at unboundedly many times. -/
private structure Stage (μ : SigmaValuation X) (V : ℕ → X) (ε : ℝ) where
  K : X
  N : ℕ
  room : ∃ b : ℝ, b < ε ∧ ∃ᶠ n in atTop, price μ K (V n) ≤ b

variable {ε : ℝ}

private def Stage.cap (s : Stage μ V ε) := s.K ⊔ V s.N

private theorem step (gen : ClopenGenerated X) (anti : Antitone V)
    (pos : ∀ n, 0 < (μ (V n)).toReal)
    (lim : Tendsto (fun n => (μ (V n)).toReal) atTop (𝓝 0))
    (i : ℕ) (s : Stage μ V ε) :
    ∃ t : Stage μ V ε, s.N < t.N ∧ s.K ≤ t.K ∧ t.cap ≤ s.cap ∧
      (∃ j ≥ s.N, 1 - 1 / (i + 1 : ℝ) < price μ t.K (V j)) ∧
      (∃ l ≥ s.N, price μ t.cap (V l) < ε) := by
  obtain ⟨b, lt, freq⟩ := s.room
  let δ := (ε - b) / 2
  have dp : 0 < δ := half_pos (sub_pos.mpr lt)
  obtain ⟨j, hj, C, sub, high, again⟩ := high_then_low gen anti pos lim freq s.N
    (show 1 - 1 / (i + 1 : ℝ) < 1 from sub_lt_self _ (by positivity)) dp
  let K := s.K ⊔ C.elt
  have room : ∃ᶠ n in atTop, price μ K (V n) ≤ b + δ :=
    again.mono fun n h => (price_sup_le _ _ _).trans (add_le_add h.1 h.2.le)
  obtain ⟨l, hl, ge⟩ := (room.and_eventually (eventually_ge_atTop s.N)).exists
  obtain ⟨m, hm, low⟩ := ((eventually_gt_atTop s.N).and (small_later lim (V l) dp)).exists
  have eq : b + δ + δ = ε := by unfold δ; ring
  refine ⟨⟨K, m, b + δ, by linarith, room⟩, hm, le_sup_left, ?_,
    ⟨j, hj, high.trans_le (price_mono le_sup_right)⟩, l, ge, ?_⟩
  · exact sup_le (sup_le le_sup_left ((sub.trans (anti hj)).trans le_sup_right))
      ((anti hm.le).trans le_sup_right)
  · exact (price_sup_le _ _ _).trans_lt ((add_lt_add_of_le_of_lt hl low).trans_eq eq)

/-- One fixed open witnesses arbitrarily large recurrent price swings.
The unconditional budget and the low-price threshold are independent. -/
theorem open_oscillation (gen : ClopenGenerated X) (anti : Antitone V)
    (pos : ∀ n, 0 < (μ (V n)).toReal)
    (lim : Tendsto (fun n => (μ (V n)).toReal) atTop (𝓝 0))
    {budget : ℝ} (cost : 0 < budget) (tol : 0 < ε) :
    ∃ W, (μ W).toReal < budget ∧
      (∀ r < (1 : ℝ), ∃ᶠ n in atTop, r < price μ W (V n)) ∧
      ∃ᶠ n in atTop, price μ W (V n) < ε := by
  obtain ⟨N, hN⟩ := (lim.eventually (gt_mem_nhds cost)).exists
  let start : Stage μ V ε := ⟨⊥, N, 0, tol,
    (Eventually.of_forall fun n => by simp [price]).frequently⟩
  choose next spec using step (ε := ε) gen anti pos lim
  let S : ℕ → Stage μ V ε := Nat.rec start next
  have ge : ∀ i, i ≤ (S i).N := by
    intro i
    induction i with
    | zero => exact Nat.zero_le _
    | succ i ih => exact Nat.succ_le_of_lt (ih.trans_lt (spec i (S i)).1)
  have mono : Monotone (fun i => (S i).K) :=
    monotone_nat_of_le_succ fun i => (spec i (S i)).2.1
  have dec : Antitone (fun i => (S i).cap) :=
    antitone_nat_of_succ_le fun i => (spec i (S i)).2.2.1
  let W := σSup fun i => (S i).K
  have bound (i : ℕ) : W ≤ (S i).cap := by
    apply σSup_le
    intro j
    rcases le_total j i with h | h
    · exact (mono h).trans le_sup_left
    · exact le_sup_left.trans (dec h)
  refine ⟨W, ?_, ?_, ?_⟩
  · have sub : W ≤ ⊥ ⊔ V N := bound 0
    rw [bot_sup_eq] at sub
    exact (ENNReal.toReal_mono (μ.measure_ne_top _) (μ.mono sub)).trans_lt hN
  · intro r lt
    apply frequently_atTop.mpr
    intro M
    obtain ⟨i, hi, ri⟩ := ((eventually_ge_atTop M).and
      (tendsto_one_div_add_atTop_nhds_zero_nat.eventually
        (gt_mem_nhds (sub_pos.mpr lt)))).exists
    obtain ⟨j, hj, high⟩ := (spec i (S i)).2.2.2.1
    refine ⟨j, hi.trans ((ge i).trans hj), ?_⟩
    have h : r < 1 - 1 / (i + 1 : ℝ) := by linarith
    exact (h.trans high).trans_le (price_mono (le_σSup (fun k => (S k).K) (i + 1)))
  · apply frequently_atTop.mpr
    intro M
    obtain ⟨l, hl, low⟩ := (spec M (S M)).2.2.2.2
    exact ⟨l, (ge M).trans hl, (price_mono (bound (M + 1))).trans_lt low⟩

theorem Approach.oscillation (a : Approach μ U V) (fit : IsFitted X)
    (gen : ClopenGenerated X)
    (zero : μ.outerSub (SigmaSublocale.iInf fun n => openSub (U n)) = 0)
    {budget : ℝ} (cost : 0 < budget) (tol : 0 < ε) :
    ∃ W, (μ W).toReal < budget ∧
      (∀ r < (1 : ℝ), ∃ᶠ n in atTop, r < price μ W (V n)) ∧
      ∃ᶠ n in atTop, price μ W (V n) < ε := by
  have t := tendsto_atTop_iInf (show Antitone (fun n => μ (V n)) from
    fun _ _ ge => μ.mono (a.anti ge))
  rw [← TailLaw.mass_decreasing μ fit a.anti, a.same_limit, zero] at t
  have lim := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp t
  rw [ENNReal.toReal_zero] at lim
  exact open_oscillation gen a.anti a.pos lim cost tol

/-- When every clopen price tends to its original value, a fixed
open price is identically zero or eventually bounded away from zero. -/
theorem ClopenLimit.eventually_positive [IsProbabilityValuation μ]
    {F : ObservationFiltration μ}
    (h : ClopenLimit μ μ V) (gen : F.Generates) (W : X) :
    (∀ n, price μ W (V n) = 0) ∨
      ∃ b : ℝ, 0 < b ∧ ∀ᶠ n in atTop, b < price μ W (V n) := by
  by_cases z : μ W = 0
  · left
    intro n
    have e := le_zero_iff.mp ((μ.mono (inf_le_right (a := V n) (b := W))).trans z.le)
    rw [price, e, ENNReal.toReal_zero, zero_div]
  have p := ENNReal.toReal_pos z (μ.measure_ne_top _)
  exact .inr ⟨_, half_pos p, (h.lower gen) W _ (half_lt_self p)⟩

end
end LocaleLean.Integration.AtZero

namespace CantorSpace.RareBlocks
open LocaleLean.Integration AtZero SigmaValuation Filter

/-- Even with exact fair prices on all n-toss bets at stage n, an
arbitrarily cheap open can have swings as close to the full unit
interval as desired. No single open has both extremes as limit points. -/
theorem fair_oscillation :
    ∃ V, Approach randomValuation neighborhoods V ∧ Matches coinReports randomValuation V ∧
      ClopenLimit randomValuation randomValuation V ∧
      (∀ budget ε : ℝ, 0 < budget → 0 < ε →
        ∃ W, (randomValuation W).toReal < budget ∧
          (∀ r < (1 : ℝ), ∃ᶠ n in atTop, r < price randomValuation W (V n)) ∧
          ∃ᶠ n in atTop, price randomValuation W (V n) < ε) ∧
      (∀ W, (∀ n, price randomValuation W (V n) = 0) ∨
        ∃ b : ℝ, 0 < b ∧ ∀ᶠ n in atTop, b < price randomValuation W (V n)) := by
  obtain ⟨V, a, m, c⟩ := fair_prefixes
  exact ⟨V, a, m, c, fun _ _ cost tol => a.oscillation NoAlarm.random_fitted
    random_clopen_cover missed_by_cover.2.2.1 cost tol, c.eventually_positive coinReports_generate⟩

end CantorSpace.RareBlocks
