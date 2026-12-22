/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Constructive.Kolmogorov

/-! # One finite set of flips is too much to ask

Every open of less than full measure can be left by flipping coins, if the flips
may depend on the word seen so far (`LowerValuation.exits_flips`). Classically a
single finite set of flips also suffices for each precision. Without choice this
stronger statement implies the limited principle of omniscience, LPO: every
binary sequence either has a `1` or is constantly `0` (`lpo_of_finiteExits`).

The open used for a binary sequence `α` says "coin number `n` is heads, where `n`
is the place of the first `1` of `α`". Its measure is at most one half. To leave
it one flips coin `n`, and `n` is known as soon as one is inside. A finite set of
flips chosen in advance bounds `n`, and a bounded search then decides `α`.
-/

open SigmaCompleteLattice SigmaSublocale

namespace Constructive

/-- The limited principle of omniscience. -/
def LPO : Prop := ∀ α : ℕ → Bool, (∃ n, α n = true) ∨ ∀ n, α n = false

/-- The first `1` of `α` is at `n`. -/
def First (α : ℕ → Bool) (n : ℕ) : Prop := α n = true ∧ ∀ k, k < n → α k = false

theorem search (α : ℕ → Bool) (n : ℕ) : (∃ k, k < n ∧ First α k) ∨ ∀ k, k < n → α k = false := by
  induction n with
  | zero => exact .inr fun k h => absurd h (Nat.not_lt_zero k)
  | succ n ih =>
    rcases ih with ⟨k, hk, h⟩ | h
    · exact .inl ⟨k, Nat.lt_succ_of_lt hk, h⟩
    · cases e : α n with
      | true => exact .inl ⟨n, Nat.lt_succ_self n, e, h⟩
      | false =>
        refine .inr fun k hk => ?_
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
        exacts [h k hk, e]

/-- The coin at place `n` is heads. -/
def Heads : ℕ → List Bool → Prop
  | _, [] => False
  | 0, b :: _ => b = true
  | n + 1, _ :: w => Heads n w

theorem Heads.append {n : ℕ} {w : List Bool} (h : Heads n w) (u : List Bool) :
    Heads n (w ++ u) := by
  induction n generalizing w with
  | zero => cases w with
    | nil => exact h.elim
    | cons b w => exact h
  | succ n ih => cases w with
    | nil => exact h.elim
    | cons b w => exact ih h

theorem Heads.of_concat_false {n : ℕ} {w : List Bool} (h : Heads n (w ++ [false])) :
    Heads n w := by
  induction n generalizing w with
  | zero => cases w with
    | nil => exact Bool.false_ne_true h
    | cons b w => exact h
  | succ n ih => cases w with
    | nil => cases n <;> exact h
    | cons b w => exact ih h

/-- Flipping earlier coins does not change this one. -/
theorem Heads.flip {n : ℕ} {s w : List Bool} (hs : s.length ≤ n) (h : Heads n w) :
    Heads n (Constructive.flip s w) := by
  induction n generalizing s w with
  | zero =>
    rw [List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hs)]
    exact h
  | succ n ih =>
    cases s with
    | nil => exact h
    | cons b s => cases w with
      | nil => exact h.elim
      | cons c w => exact ih (Nat.le_of_succ_le_succ hs) h

theorem many_heads_le {p n : ℕ} {c : ℤ} (h : Many (Heads p) n c) : c * 2 ≤ 2 ^ n := by
  induction n generalizing p c with
  | zero =>
    rcases h with h | ⟨_, h⟩
    · rw [Int.pow_zero]; omega
    · cases p <;> exact h.elim
  | succ n ih =>
    obtain ⟨i, j, e, hi, hj⟩ := h
    rw [Int.pow_succ]
    cases p with
    | zero =>
      have := hi.empty fun _ h => Bool.false_ne_true h
      have k := not_fair_lt.mp (fair_top_le 0) n j (hj.mono fun _ _ => trivial)
      rw [Int.pow_zero, Int.one_mul, Int.mul_one] at k
      omega
    | succ p =>
      have := ih hi
      have := ih hj
      omega

theorem many_heads (n : ℕ) : Many (Heads n) (n + 1) (2 ^ n) := by
  induction n with
  | zero => exact ⟨0, 1, by decide, .inl (Int.le_refl _), .inr ⟨Int.le_refl _, rfl⟩⟩
  | succ n ih => exact ⟨2 ^ n, 2 ^ n, by rw [Int.pow_succ]; omega, ih, ih⟩

/-- "The coin at the place of the first `1` of `α` is heads." -/
def firstHeads (α : ℕ → Bool) : CoinOpen where
  mem w := ∃ n, First α n ∧ Heads n w
  append u h := h.imp fun _ h => ⟨h.1, h.2.append u⟩
  glue h := (h false).imp fun _ h => ⟨h.1, h.2.of_concat_false⟩

theorem First.unique {α : ℕ → Bool} {m n : ℕ} (h : First α m) (k : First α n) : m = n := by
  rcases Nat.lt_trichotomy m n with l | l | l
  · exact absurd ((k.2 m l).symm.trans h.1) Bool.false_ne_true
  · exact l
  · exact absurd ((h.2 n l).symm.trans k.1) Bool.false_ne_true

/-- Its measure is at most one half, whatever `α` is. -/
theorem firstHeads_lessThanFull (α : ℕ → Bool) : LowerValuation.LessThanFull fair
    (firstHeads α) := by
  refine LowerValuation.lessThanFull_fair.mpr ⟨1, 1, by decide, fun n c h => ?_⟩
  rw [Int.one_mul, Int.pow_one]
  have h' : Many (fun v => False ∨ (firstHeads α).mem v) n c := h.mono fun _ => .inr
  rcases h'.or_split with ⟨_, p, hp, _⟩ | h'
  · refine many_heads_le (p := p) (h.mono ?_)
    rintro v ⟨q, hq, hv⟩
    rwa [hp.unique hq]
  · have := h'.empty fun _ => id
    have := two_pow_pos n
    omega

/-- The length of the longest word in a list. -/
def maxLength : List (List Bool) → ℕ
  | [] => 0
  | s :: l => s.length + maxLength l

theorem heads_stays {α : ℕ → Bool} {n : ℕ} (h : First α n) {w : List Bool} (hw : Heads n w)
    (l : List (List Bool)) (hl : maxLength l ≤ n) :
    (LowerValuation.stays flips (firstHeads α) l).mem w := by
  induction l with
  | nil => trivial
  | cons s l ih =>
    rw [maxLength] at hl
    exact ⟨⟨n, h, hw.flip (by omega)⟩, ih (by omega)⟩

/-- **Finite sets of flips would decide every binary sequence.** -/
theorem lpo_of_finiteExits
    (h : ∀ U, LowerValuation.LessThanFull fair U → LowerValuation.FiniteExits fair flips U) :
    LPO := by
  intro α
  obtain ⟨l, hl⟩ := h _ (firstHeads_lessThanFull α) 2
  rcases search α (maxLength l) with ⟨k, _, hk⟩ | none
  · exact .inl ⟨k, hk.1⟩
  refine .inr fun n => ?_
  cases e : α n with
  | false => rfl
  | true =>
    exfalso
    rcases search α (n + 1) with ⟨p, _, hp⟩ | no
    · have big : maxLength l ≤ p := Nat.le_of_not_lt fun lt =>
        Bool.false_ne_true ((none p lt).symm.trans hp.1)
      have k := not_fair_lt.mp hl _ _ ((many_heads p).mono fun w hw => heads_stays hp hw l big)
      rw [Int.pow_succ] at k
      have := two_pow_pos p
      omega
    · exact Bool.false_ne_true ((no n (Nat.lt_succ_self n)).symm.trans e)

end Constructive
