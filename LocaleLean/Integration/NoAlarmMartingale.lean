/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.L1Cantor
import LocaleLean.Integration.Maximal

/-! # Pricing the no-alarm prize on the random quotient

Every finite report has a refinement worth zero. Yet for every positive
tolerance, all sufficiently late price tables have entries within that
tolerance of one. The price tables converge to the prize in L¹.
-/

namespace CantorSpace
open LocaleLean.Integration SigmaValuation SigmaCompleteLattice Filter
open scoped LocaleIntegral ENNReal Topology
noncomputable section

def prefixObservation (n : ℕ) : Observation randomValuation where
  Index := Fin n → Bool
  cell w := randomMap (prefixCylinder w).elt
  disjoint := by
    intro i j h
    have e : (prefixCylinder i).elt ⊓ (prefixCylinder j).elt = ⊥ :=
      congrArg Clopen.elt (prefix_disjoint h).eq_bot
    apply disjoint_iff.mpr
    rw [← randomMap.map_inf, e, randomMap.map_bot]
  cover := random_prefix_top n
  positive := by
    intro i
    rw [randomValuation_map, prefix_probability]
    exact pow_ne_zero _ (ENNReal.inv_ne_zero.mpr (by simp))

def coinReports : ObservationFiltration randomValuation where
  atTime := prefixObservation
  refine h w := ⟨_, random_prefix_le h w⟩

theorem coinReports_generate : coinReports.Generates := by
  intro U
  obtain ⟨C, he, h⟩ := random_prefix_cover U
  refine ⟨fun i => (C i).elt, he, fun i => ?_⟩
  dsimp only
  rcases h i with e | ⟨n, w, e⟩
  · rw [e]
    exact ⟨0, fun _ => Or.inr disjoint_bot_right⟩
  rw [e]
  exact ⟨n, (prefixObservation n).self_refines.decides w⟩

theorem tendsto_coinPrices (x : L¹ₗ randomValuation) :
    Tendsto (coinReports.prices x) atTop (𝓝 x) :=
  coinReports.tendsto_prices coinReports_generate x

namespace NoAlarm

def price (n : ℕ) (w : Fin n → Bool) : ℝ := (prefixObservation n).quote prize w

theorem fair : coinReports.Martingale (coinReports.prices prize) :=
  coinReports.martingale_prices prize

theorem recovers_prize : Tendsto (coinReports.prices prize) atTop (𝓝 prize) :=
  tendsto_coinPrices prize

/-- Even with the small exceptional opens, the limiting class has no
continuous real-valued representative on the entire random quotient. -/
theorem no_representative : ¬ ∃ F, prize.Represents F := by
  rintro ⟨F, h, he⟩
  have pos := ENNReal.toReal_pos (loss_pos h.parts he).ne' h.parts.neg_fin
  have eq := norm_eq_price
  rw [← he, SignedLayer.norm_eq, h.parts.variation_of_disjoint h.disjoint_parts,
    IntegrablePair.cost, ENNReal.toReal_add h.parts.pos_fin h.parts.neg_fin,
    SignedLayer.integral_mk] at eq
  linarith

theorem value_eq (V : RandomOpens) :
    prize.integralOn V = (randomValuation V).toReal - (randomValuation (alarm ⊓ V)).toReal := by
  rw [prize, closedIndicator_integralOn, restrictClosed_apply,
    ENNReal.toReal_sub_of_le (randomValuation.mono inf_le_right)
      (randomValuation.measure_ne_top _)]

theorem price_add_risk (n : ℕ) (w : Fin n → Bool) :
    price n w + (randomValuation (alarm ⊓ (prefixObservation n).cell w)).toReal /
      (prefixObservation n).weight w = 1 := by
  unfold price Observation.quote
  rw [← add_div, value_eq, sub_add_cancel]
  exact div_self ((prefixObservation n).weight_pos w).ne'

def child {n : ℕ} (w : Fin n → Bool) (b : Bool) : Fin (n+1) → Bool :=
  Fin.snoc w b

/-- The two possible quotes after one more fair toss average to today's quote. -/
theorem quote_children (s : L¹ₗ randomValuation) (n : ℕ) (w : Fin n → Bool) :
    (prefixObservation n).quote s w =
      ((prefixObservation (n+1)).quote s (child w false) +
        (prefixObservation (n+1)).quote s (child w true)) / 2 := by
  let A := (prefixObservation n).cell w
  let B := fun b => (prefixObservation (n+1)).cell (child w b)
  have sub (b) : B b ≤ A := by
    have e : (fun j : Fin n => child w b (Fin.castLE (Nat.le_succ n) j)) = w := by
      funext j
      change child w b j.castSucc = w j
      simp [child]
    have h := random_prefix_le (Nat.le_succ n) (child w b)
    rw [e] at h
    exact h
  have dis : Disjoint (B false) (B true) := by
    apply (prefixObservation (n+1)).disjoint
    intro e
    have h := congrFun (show child w false = child w true from e) (Fin.last n)
    simp [child] at h
  have mass (b) : (randomValuation (B b)).toReal = (randomValuation A).toReal / 2 := by
    change (randomValuation (randomMap (prefixCylinder (child w b)).elt)).toReal =
      (randomValuation (randomMap (prefixCylinder w).elt)).toReal / 2
    rw [randomValuation_map, randomValuation_map, prefix_probability, prefix_probability,
      pow_succ, ENNReal.toReal_mul, ENNReal.toReal_inv, div_eq_mul_inv]
    simp
  have cover : B false ⊔ B true = A := by
    apply randomValuation_faithful _ _ (sup_le (sub _) (sub _))
    apply (ENNReal.toReal_eq_toReal_iff' (randomValuation.measure_ne_top _)
      (randomValuation.measure_ne_top _)).mp
    rw [randomValuation.map_sup_of_Disjoint dis, ENNReal.toReal_add
      (randomValuation.measure_ne_top _) (randomValuation.measure_ne_top _), mass, mass,
      add_halves]
  have add : s.integralOn A = s.integralOn (B false) + s.integralOn (B true) := by
    rw [← cover]
    induction s using Quotient.inductionOn with
    | _ p =>
      change p.integralOn _ = p.integralOn _ + p.integralOn _
      simp only [IntegrablePair.integralOn, SigmaValuation.map_sup_of_Disjoint _ dis,
        ENNReal.toReal_add (p.pos_fin_on _) (p.pos_fin_on _),
        ENNReal.toReal_add (p.neg_fin_on _) (p.neg_fin_on _)]
      ring
  have eq (b) : (prefixObservation (n+1)).quote s (child w b) * ((randomValuation A).toReal / 2) =
      s.integralOn (B b) := by
    rw [← mass b]
    exact (prefixObservation (n+1)).quote_mul s _
  have hw : 0 < (randomValuation A).toReal := (prefixObservation n).weight_pos w
  apply (div_eq_iff hw.ne').mpr
  change s.integralOn A = _ * (randomValuation A).toReal
  rw [add, ← eq, ← eq]
  ring

theorem price_children (n : ℕ) (w : Fin n → Bool) :
    price n w = (price (n+1) (child w false) + price (n+1) (child w true)) / 2 :=
  quote_children prize n w

theorem price_lt_one (n : ℕ) (w : Fin n → Bool) : 0 ≤ price n w ∧ price n w < 1 := by
  let V := (prefixObservation n).cell w
  have hv : randomValuation (alarm ⊓ V) ≠ 0 := by
    intro h
    have e := randomValuation_faithful ⊥ (alarm ⊓ V) bot_le (by simp [h])
    have z := RareBlocks.dense_tail 2 V e.symm
    exact (prefixObservation n).positive w (by change randomValuation V = 0; rw [z]; simp)
  have hp := ENNReal.toReal_pos hv (randomValuation.measure_ne_top _)
  have hw := (prefixObservation n).weight_pos w
  refine ⟨div_nonneg (value_on _).1 hw.le, (div_lt_iff₀ hw).mpr ?_⟩
  rw [one_mul, value_eq]
  exact sub_lt_self _ hp

theorem zero_of_alarm {n : ℕ} {w : Fin n → Bool} (h : (prefixObservation n).cell w ≤ alarm) :
    price n w = 0 := by
  unfold price Observation.quote
  rw [value_eq, inf_eq_right.mpr h, sub_self, zero_div]

/-- No finite report rules out a later confirmed alarm. -/
theorem later_zero (m : ℕ) (w : Fin m → Bool) :
    ∃ n > m, ∃ v : Fin n → Bool,
      (prefixObservation n).cell v ≤ (prefixObservation m).cell w ∧ price n v = 0 := by
  let V := (prefixObservation m).cell w
  have ne : alarm ⊓ V ≠ ⊥ := by
    intro h
    have e := RareBlocks.dense_tail 2 V h
    exact (prefixObservation m).positive w (by change randomValuation V = 0; rw [e]; simp)
  obtain ⟨C, he, hc⟩ := random_prefix_cover (alarm ⊓ V)
  obtain ⟨i, hi⟩ : ∃ i, (C i).elt ≠ ⊥ := by
    by_contra! h
    exact ne (he.symm.trans (bot_unique (σSup_le _ _ fun i => (h i).le)))
  have le := (le_σSup (fun j => (C j).elt) i).trans he.le
  rcases hc i with e | ⟨k, u, e⟩
  · exact (hi (by rw [e]; rfl)).elim
  rw [e] at le
  let n := max (m+1) k
  let v : Fin n → Bool := fun j => if h : j.val < k then u ⟨j.val, h⟩ else false
  have sub : (prefixObservation n).cell v ≤ (prefixObservation k).cell u := by
    have h := random_prefix_le (show k ≤ n from le_max_right _ _) v
    have eq : (fun j : Fin k => v (Fin.castLE (le_max_right (m+1) k) j)) = u := by
      funext j
      simp [v, j.isLt]
    rw [eq] at h
    exact h
  have h : (prefixObservation n).cell v ≤ alarm ⊓ V := sub.trans le
  exact ⟨n, Nat.lt_of_succ_le (le_max_left _ _), v, h.trans inf_le_right,
    zero_of_alarm (h.trans inf_le_left)⟩

/-- The amount paid on the alarm open measures the remaining uncertainty. -/
theorem uncertainty (P : Observation randomValuation) :
    (P.condExp prize).integralOn alarm =
      ∑ i, (1 - P.quote prize i) * prize.integralOn (P.cell i) := by
  rw [Observation.condExp_apply, Observation.integralOn_table]
  apply Finset.sum_congr rfl
  intro i _
  rw [inf_comm]
  have h := P.quote_mul prize i
  unfold Observation.weight at h
  have e := value_eq (P.cell i)
  linear_combination h + P.quote prize i * e

theorem eventually_near_one {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∃ w : Fin n → Bool, 1 - ε < price n w := by
  have t := (SignedLayer.integralOnL randomValuation alarm).continuous.continuousAt.tendsto.comp
    recovers_prize
  have small : prize.integralOn alarm < ε * prize.integral := by
    rw [value_eq, inf_idem, sub_self]
    exact mul_pos hε (by linarith [half_le])
  filter_upwards [t.eventually (gt_mem_nhds small)] with n hn
  by_contra! h
  let P := prefixObservation n
  change (P.condExp prize).integralOn alarm < ε * prize.integral at hn
  rw [uncertainty, ← P.sum_integral prize, Finset.mul_sum] at hn
  apply hn.not_ge
  apply Finset.sum_le_sum
  intro i _
  exact mul_le_mul_of_nonneg_right (le_sub_comm.mpr (h i)) (value_on _).1

/-- Late price swings of over half a coin cannot be ruled out uniformly. -/
theorem late_swing (N : ℕ) :
    ∃ m ≥ N, ∃ n > m, ∃ (w : Fin m → Bool) (v : Fin n → Bool),
      (prefixObservation n).cell v ≤ (prefixObservation m).cell w ∧
        1 / 2 < price m w - price n v := by
  obtain ⟨m, hm, w, hw⟩ := ((eventually_ge_atTop N).and
    (eventually_near_one (show (0 : ℝ) < 1 / 2 by norm_num))).exists
  obtain ⟨n, hn, v, h, e⟩ := later_zero m w
  exact ⟨m, hm, n, hn, w, v, h, by linarith⟩

/-- All reports outside one small open stabilize. The earlier quote
is read on the unique ancestor cell of the later report. -/
theorem almost_uniform {δ : ℝ} (hd : 0 < δ) :
    ∃ U : RandomOpens, (randomValuation U).toReal < δ ∧ ∀ t : ℝ, 0 < t → ∃ N : ℕ,
      ∀ n (h : N ≤ n) (v : Fin n → Bool), ¬ (prefixObservation n).cell v ≤ U →
        |price n v - price N ((coinReports.refine h).parent v)| < t :=
  coinReports.almost_uniform prize hd

end NoAlarm
end
end CantorSpace
