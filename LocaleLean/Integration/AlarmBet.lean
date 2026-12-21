/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/

import LocaleLean.Integration.OneJump
import LocaleLean.Integration.NoAlarmMartingale

/-! # A bounded martingale for every open alarm on random coins

As soon as a finite prefix certifies U, bet one unit on the next
fresh toss, then keep the result forever. The price is zero before
payment and ±1 afterwards. Every open of the random locale occurs as
the eventual nonzero region of such a martingale.
-/

open scoped LocaleIntegral ENNReal Topology
namespace CantorSpace.AlarmBet
open LocaleLean.Integration ObservationFiltration SigmaValuation SigmaCompleteLattice Filter
open NoAlarm (child quote_children)
noncomputable section
variable (U : RandomOpens)

def initial {n : ℕ} (w : Fin (n + 1) → Bool) : Fin n → Bool := fun i => w i.castSucc

theorem initial_child {n : ℕ} (w : Fin n → Bool) (b : Bool) : initial (child w b) = w := by
  funext i
  simp [initial, child]

theorem initial_le {n : ℕ} (w : Fin (n + 1) → Bool) :
    (prefixObservation (n+1)).cell w ≤ (prefixObservation n).cell (initial w) :=
  random_prefix_le (Nat.le_succ n) w

open Classical in
def step {n : ℕ} (w : Fin n → Bool) (p : ℝ) (b : Bool) : ℝ :=
  if p = 0 ∧ (prefixObservation n).cell w ≤ U then (if b then 1 else -1) else p

def value : (n : ℕ) → (Fin n → Bool) → ℝ
  | 0, _ => 0
  | n+1, w => step U (initial w) (value n (initial w)) (w (Fin.last n))

theorem child_value {n : ℕ} (w : Fin n → Bool) (b : Bool) :
    value U (n+1) (child w b) = step U w (value U n w) b := by
  rw [value, initial_child]
  simp [child]

theorem magnitude (n : ℕ) (w : Fin n → Bool) :
    value U n w = 0 ∨ |value U n w| = 1 := by
  induction n with
  | zero => exact .inl rfl
  | succ n ih =>
    rw [value, step]
    split
    · right; split <;> norm_num
    exact ih _

theorem paid_inside {n : ℕ} {w : Fin n → Bool} (nz : value U n w ≠ 0) :
    (prefixObservation n).cell w ≤ U := by
  induction n with
  | zero => exact (nz rfl).elim
  | succ n ih =>
    apply (initial_le w).trans
    rw [value, step] at nz
    split at nz
    next h => exact h.2
    exact ih nz

theorem pay_next {n : ℕ} {w : Fin (n + 1) → Bool}
    (inU : (prefixObservation n).cell (initial w) ≤ U) : value U (n+1) w ≠ 0 := by
  rw [value, step]
  split
  · split <;> norm_num
  next no => exact fun z => no ⟨z, inU⟩

theorem frozen {n m : ℕ} (le : n ≤ m) (w : Fin m → Bool)
    (nz : value U n (fun i => w (Fin.castLE le i)) ≠ 0) :
    value U m w = value U n (fun i => w (Fin.castLE le i)) := by
  induction m, le using Nat.le_induction with
  | base => rfl
  | succ m before ih =>
    have eq := ih (initial w) nz
    have ne : value U m (initial w) ≠ 0 := fun z => nz (eq.symm.trans z)
    rw [value, step, ite_eq_right (fun h => ne h.1)]
    exact eq

def prices (n : ℕ) : (prefixObservation n).Index → ℝ := value U n

def account (n : ℕ) : L¹ₗ randomValuation := (prefixObservation n).table (prices U n)

theorem fair_step (n : ℕ) :
    (prefixObservation n).condExp (account U (n+1)) = account U n := by
  rw [Observation.condExp_apply]
  apply congrArg (prefixObservation n).table
  funext w
  change Fin n → Bool at w
  rw [quote_children, account, Observation.quote_table]
  change (value U (n+1) (child w false) + value U (n+1) (child w true)) / 2 = value U n w
  rw [child_value, child_value]
  unfold step
  split
  next h => rw [h.1]; norm_num
  ring

theorem fair : coinReports.Martingale (account U) := by
  intro n m le
  induction m, le using Nat.le_induction with
  | base => exact (prefixObservation n).condExp_table (prices U n)
  | succ m h ih =>
    rw [← (coinReports.refine h).coarse_fine]
    exact (congrArg (coinReports.atTime n).condExp (fair_step U m)).trans ih

theorem quoted {n m : ℕ} (le : n ≤ m) (w : Fin m → Bool) :
    (prefixObservation m).quote (account U n) w = value U n (fun i => w (Fin.castLE le i)) := by
  have sub : (prefixObservation m).cell w ≤
      (prefixObservation n).cell (fun i => w (Fin.castLE le i)) := random_prefix_le le w
  unfold Observation.quote account
  rw [(prefixObservation n).table_on (prices U n) _ sub]
  exact mul_div_cancel_right₀ _ ((prefixObservation m).weight_pos w).ne'

theorem bounded (n : ℕ) (w : (prefixObservation n).Index) :
    |(prefixObservation n).quote (account U n) w| ≤ 1 := by
  rw [quoted U le_rfl w]
  rcases magnitude U n (fun i => w (Fin.castLE le_rfl i)) with z | e
  · rw [z]; norm_num
  exact e.le

theorem jumps : coinReports.OneJump (account U) 1 where
  mart := fair U
  pos := one_pos
  gap n w := by
    change Fin n → Bool at w
    change (prefixObservation n).quote (account U n) w ≠ 0 →
      1 ≤ |(prefixObservation n).quote (account U n) w|
    rw [quoted U le_rfl w]
    exact fun ne => ((magnitude U n _).resolve_left ne).ge
  fixed := by
    intro n m le w
    change Fin m → Bool at w
    change (prefixObservation m).quote (account U n) w ≠ 0 →
      (prefixObservation m).quote (account U m) w = (prefixObservation m).quote (account U n) w
    rw [quoted U le w, quoted U le_rfl w]
    exact frozen U le w

theorem uniform : coinReports.UniformlyIntegrable (account U) := by
  intro ε he
  refine ⟨1, zero_le_one, fun n => ?_⟩
  change dist (account U n) ((prefixObservation n).capped 1 (account U n)) < ε
  rw [Observation.capped]
  simp_rw [fun i => Observation.clip_eq (bounded U n i)]
  rw [← Observation.condExp_apply]
  have eq : (prefixObservation n).condExp (account U n) = account U n := fair U le_rfl
  rwa [eq, dist_self]

theorem converges : ∃ x : L¹ₗ randomValuation,
    Tendsto (account U) atTop (𝓝 x) ∧ coinReports.prices x = account U :=
  (fair U).converges (uniform U)

theorem triggered {n : ℕ} (w : Fin n → Bool) (yes : (prefixObservation n).cell w ≤ U) :
    (prefixObservation n).cell w ≤ (OneJump.paid coinReports (account U) (n+1)).elt := by
  rw [← top_inf_eq ((prefixObservation n).cell w), ← (prefixObservation (n+1)).cover,
    Finset.sup_inf_distrib_right]
  apply Finset.sup_le
  intro v _
  change Fin (n + 1) → Bool at v
  by_cases e : initial v = w
  · refine inf_le_left.trans ((prefixObservation (n+1)).cell_le_large _ _ v ?_)
    exact abs_pos.mpr (by
      rw [quoted U le_rfl v]
      exact pay_next U (w := v) (e.symm ▸ yes))
  exact (((prefixObservation n).disjoint e).mono_left (initial_le v)).le_bot.trans bot_le

/-- Every open alarm, including an alarm without an open complement,
is the eventual nonzero region of the corresponding account. -/
theorem ever_eq : OneJump.ever coinReports (account U) = U := by
  apply le_antisymm
  · apply σSup_le
    intro n
    apply Finset.sup_le
    intro w mem
    change Fin n → Bool at w
    have nz : (prefixObservation n).quote (account U n) w ≠ 0 :=
      abs_pos.mp (Finset.mem_filter.mp mem).2
    rw [quoted U le_rfl w] at nz
    exact paid_inside U (w := w) nz
  obtain ⟨C, cov, cells⟩ := random_prefix_cover U
  apply cov.ge.trans
  apply σSup_le
  intro i
  rcases cells i with z | ⟨n, w, eq⟩
  · rw [z]; exact bot_le
  have sub := (le_σSup (fun j => (C j).elt) i).trans cov.le
  rw [eq] at sub ⊢
  exact (triggered U w sub).trans
    (le_σSup (fun j => (OneJump.paid coinReports (account U) j).elt) (n+1))

open TailLaw Conditioning NoAlarm

theorem empty : coinReports.divergence (account U) = ⊥ := (jumps U).empty

variable {Y : Type} [SigmaFrame Y]

theorem deadlines_iff (b : RandomOpens →σ Y) {t : ℝ} (ht : 0 ≤ t) (lt : t < 1) :
    Deadlines b (coinReports.swings (account U) t) ↔ IsComplemented (b U) := by
  rw [(jumps U).deadlines_iff b ht lt, ever_eq]

theorem locally_iff (b : RandomOpens →σ Y) :
    coinReports.LocallyCauchy (account U) b ↔ IsComplemented (b U) := by
  rw [(jumps U).locally_iff b, ever_eq]

theorem common_iff (b : RandomOpens →σ Y) :
    (∃ W : ℕ → Y, σSup W = ⊤ ∧ ∀ i,
      On (fun k => coinReports.swings (account U) (1 / (k+1 : ℝ))) b (W i)) ↔
      IsComplemented (b U) := by
  rw [(jumps U).common_iff b, ever_eq]

theorem exact_cover_iff (b : RandomOpens →σ Y) :
    Deadlines b (coinReports.swings (account U) 0) ↔ IsComplemented (b U) :=
  deadlines_iff U b le_rfl zero_lt_one

/-- Empty divergence does not give local deadlines even at one
fixed positive accuracy for a uniformly bounded martingale. -/
theorem empty_without_deadlines :
    ∃ s, coinReports.Martingale s ∧
      (∀ n w, |(prefixObservation n).quote (s n) w| ≤ 1) ∧
      coinReports.UniformlyIntegrable s ∧ coinReports.divergence s = ⊥ ∧
      ¬ Deadlines SigmaFrameHom.id (coinReports.swings s (1/2)) ∧
      ¬ coinReports.LocallyCauchy s SigmaFrameHom.id :=
  ⟨account alarm, fair alarm, bounded alarm, uniform alarm, empty alarm,
    fun d => no_complement ((deadlines_iff alarm _ (by norm_num) (by norm_num)).mp d),
    fun l => no_complement ((locally_iff alarm _).mp l)⟩

variable {ι : Type*} (x : ι → L¹ₗ randomValuation)

/-- The single fixed tolerance 1/2 and these ternary martingales
test whether any chosen family of continuous prices is full. -/
theorem full_iff_alarm :
    Function.Bijective (incl random_fitted x) ↔ ∀ A,
      Deadlines (base random_fitted x) (coinReports.swings (account A) (1/2)) := by
  rw [incl_bijective_iff]
  exact forall_congr' fun A => (deadlines_iff A _ (by norm_num) (by norm_num)).symm

/-- Every preselected countable family of prices fails even for
one-jump bets that pay with arbitrarily small probability. -/
theorem rare_failure [Countable ι] {ε : ℝ} (he : 0 < ε) :
    ∃ A, (randomValuation A).toReal < ε ∧
      ¬ Deadlines (base random_fitted x) (coinReports.swings (account A) (1/2)) := by
  obtain ⟨A, small, dense⟩ := CountablePrices.small_dense_alarm x (lt_min he zero_lt_one)
  refine ⟨A, small.trans_le (min_le_left _ _), fun yes => ?_⟩
  obtain ⟨W, c⟩ := (deadlines_iff A _ (by norm_num) (by norm_num)).mp yes
  have z : W = ⊥ := by_contra fun ne => dense W ne c.symm.inf_eq_bot
  have eq := c.sup_eq_top
  rw [z, sup_bot_eq] at eq
  rw [← law_base random_fitted x A, eq, law_top,
    SigmaValuation.IsProbabilityValuation.measure_top, ENNReal.toReal_one] at small
  exact small.not_ge (min_le_right _ _)

end
end CantorSpace.AlarmBet
