/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/

import LocaleLean.Integration.NoAlarmMartingale

/-! # A bounded fair bet whose sign reverses on tails

A signed stake d pays d on heads and −d on tails. After heads the
stake is halved, after tails its sign is reversed. The account stays
bounded. For each desired accuracy enough heads certify stability, but
a long run of tails preserves the size of the next change.
-/

open scoped LocaleIntegral ENNReal Topology
namespace CantorSpace.Stake
open LocaleLean.Integration ObservationFiltration SigmaValuation Filter
open NoAlarm (child quote_children)
noncomputable section

def stake (x : ℕ → Bool) : ℕ → ℝ
  | 0 => 1
  | n+1 => if x n then stake x n / 2 else -stake x n

def value (x : ℕ → Bool) : ℕ → ℝ
  | 0 => 0
  | n+1 => if x n then value x n + stake x n else value x n - stake x n

theorem change_size (x : ℕ → Bool) (n : ℕ) :
    |value x (n+1) - value x n| = |stake x n| := by
  cases h : x n <;> simp [value, h, sub_eq_add_neg, add_assoc, add_comm]

theorem stake_pos (x : ℕ → Bool) (n : ℕ) : 0 < |stake x n| := by
  induction n with
  | zero => simp [stake]
  | succ n ih =>
    cases h : x n <;> simp [stake, h, abs_pos.mp ih]

theorem stake_le (x : ℕ → Bool) : Antitone fun n => |stake x n| := by
  apply antitone_nat_of_succ_le
  intro n
  cases h : x n <;> simp [stake, h, abs_div]

/-- Twice the midpoint of the two values on a run of tails. -/
def center (x : ℕ → Bool) (n : ℕ) := 2 * value x n - stake x n

theorem move (x : ℕ → Bool) (n : ℕ) :
    |center x (n+1) - center x n| + 5 * |stake x (n+1)| = 5 * |stake x n| := by
  cases h : x n
  · have eq : center x (n+1) = center x n := by simp [center, value, stake, h]; ring
    simp [eq, stake, h]
  · have eq : center x (n+1) - center x n = 5 * stake x n / 2 := by
      simp [center, value, stake, h]
      ring
    rw [eq, stake, ite_eq_left h, abs_div, abs_div, abs_mul]
    norm_num
    ring

theorem movement (x : ℕ → Bool) {n m : ℕ} (h : n ≤ m) :
    |center x m - center x n| + 5 * |stake x m| ≤ 5 * |stake x n| := by
  induction m, h using Nat.le_induction with
  | base => simp
  | succ m _ ih =>
    linarith only [ih, move x m, abs_sub_le (center x (m+1)) (center x m) (center x n)]

/-- This bound holds for every continuation of a prefix. -/
theorem future (x : ℕ → Bool) {n m : ℕ} (h : n ≤ m) :
    |value x m - value x n| ≤ 3 * |stake x n| := by
  have a := movement x h
  rw [← le_sub_iff_add_le, abs_le, center, center] at a
  rw [abs_le]
  constructor <;> linarith only [a, abs_nonneg (stake x m), le_abs_self (stake x m),
    neg_le_abs (stake x m), le_abs_self (stake x n), neg_le_abs (stake x n)]

theorem bounded (x : ℕ → Bool) (m : ℕ) : |value x m| ≤ 3 := by
  simpa [value, stake] using future x (Nat.zero_le m)

theorem depends {x y : ℕ → Bool} {n : ℕ} (h : ∀ i < n, x i = y i) :
    value x n = value y n ∧ stake x n = stake y n := by
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    obtain ⟨a, b⟩ := ih fun i hi => h i (by omega)
    simp [value, stake, h n (Nat.lt_succ_self _), a, b]

def pad {n : ℕ} (w : Fin n → Bool) (i : ℕ) : Bool := if h : i < n then w ⟨i,h⟩ else false

theorem pad_eq {n : ℕ} (w : Fin n → Bool) (i : Fin n) : pad w i = w i :=
  dite_eq_left i.isLt

def quote (n : ℕ) (w : Fin n → Bool) := value (pad w) n

theorem child_quote (n : ℕ) (w : Fin n → Bool) (b : Bool) :
    quote (n+1) (child w b) = if b then quote n w + stake (pad w) n
      else quote n w - stake (pad w) n := by
  have eq : ∀ i < n, pad (child w b) i = pad w i := by
    intro i hi
    change pad (child w b) (⟨i, hi⟩ : Fin n).castSucc = pad w (⟨i, hi⟩ : Fin n)
    have same (j : Fin n) : child w b j.castSucc = w j := by simp [child]
    rw [pad_eq, pad_eq]
    exact same ⟨i, hi⟩
  have e : pad (child w b) n = b := by
    change pad (child w b) (Fin.last n) = b
    rw [pad_eq]
    simp [child]
  rw [quote, value, e, (depends eq).1, (depends eq).2]
  rfl

def prices (n : ℕ) : (prefixObservation n).Index → ℝ := quote n

def account (n : ℕ) : L¹ₗ randomValuation := (prefixObservation n).table (prices n)

theorem one_step (n : ℕ) : (prefixObservation n).condExp (account (n+1)) = account n := by
  rw [Observation.condExp_apply]
  change _ = (prefixObservation n).table (prices n)
  apply congrArg (prefixObservation n).table
  funext w
  change Fin n → Bool at w
  rw [quote_children, account, Observation.quote_table]
  change (quote (n+1) (child w false) + quote (n+1) (child w true)) / 2 = quote n w
  rw [child_quote, child_quote]
  simp only [Bool.false_eq_true, ↓reduceIte]
  ring

theorem fair : coinReports.Martingale account := by
  intro n m le
  induction m, le using Nat.le_induction with
  | base => exact (prefixObservation n).condExp_table (prices n)
  | succ m h ih =>
    rw [← (coinReports.refine h).coarse_fine]
    exact (congrArg (coinReports.atTime n).condExp (one_step m)).trans ih

theorem uniform : coinReports.UniformlyIntegrable account := by
  intro ε he
  refine ⟨3, by norm_num, fun n => ?_⟩
  change dist (account n) ((prefixObservation n).capped 3 (account n)) < ε
  rw [Observation.capped, account, Observation.quote_table]
  have h (w : (prefixObservation n).Index) : Observation.clip 3 (prices n w) = prices n w :=
    Observation.clip_eq (bounded (pad w) n)
  simp_rw [h]
  rwa [dist_self]

theorem converges :
    ∃ x : L¹ₗ randomValuation, Tendsto account atTop (𝓝 x) ∧ coinReports.prices x = account :=
  fair.converges uniform

end
end CantorSpace.Stake
