/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import Mathlib.Order.Basic

/-! # Principles between constructive and classical logic

Statements that fail without choice can still be compared. Each is equivalent to some principle,
and the principle says what is missing. The ones used here, from strong to weak:

* excluded middle, `p ∨ ¬ p` for every proposition;
* partial numbers are bounded (`PartialBounded`): a set of natural numbers with at most one
  member has an upper bound;
* the limited principle of omniscience (`LPO`): a binary sequence has a `1` or is constantly `0`;
* Markov's principle (`Markov`): a search that cannot fail succeeds.

Each implies the next. A partial number cannot be unbounded (`notNot_bounds`), although no
bound can be given. `Bounds` lets one proof cover both readings.
-/

namespace Constructive

/-- The limited principle of omniscience. -/
def LPO : Prop := ∀ α : ℕ → Bool, (∃ n, α n = true) ∨ ∀ n, α n = false

/-- Markov's principle: a search that cannot fail succeeds. -/
def Markov : Prop := ∀ α : ℕ → Bool, (¬ ∀ n, α n = false) → ∃ n, α n = true

theorem markov_of_lpo (h : LPO) : Markov := fun α no => (h α).resolve_right no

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

theorem First.unique {α : ℕ → Bool} {m n : ℕ} (h : First α m) (k : First α n) : m = n := by
  rcases Nat.lt_trichotomy m n with l | l | l
  · exact absurd ((k.2 m l).symm.trans h.1) Bool.false_ne_true
  · exact l
  · exact absurd ((h.2 n l).symm.trans k.1) Bool.false_ne_true

/-- **Partial numbers are bounded.** A set of natural numbers with at most one member has an
upper bound. The set may be empty, and it need not be known whether it is. -/
def PartialBounded : Prop :=
  ∀ P : ℕ → Prop, (∀ m n, P m → P n → m = n) → ∃ N, ∀ n, P n → n < N

theorem partialBounded_of_em (em : ∀ p : Prop, p ∨ ¬ p) : PartialBounded := fun P one => by
  rcases em (∃ n, P n) with ⟨n, hn⟩ | none
  · exact ⟨n + 1, fun m hm => by rw [one m n hm hn]; exact Nat.lt_succ_self n⟩
  · exact ⟨0, fun n hn => (none ⟨n, hn⟩).elim⟩

/-- A bound for the place of the first `1` decides a binary sequence. -/
theorem lpo_of_bound (α : ℕ → Bool) {N : ℕ} (hN : ∀ n, First α n → n < N) :
    (∃ n, α n = true) ∨ ∀ n, α n = false := by
  rcases search α N with ⟨k, _, hk⟩ | none
  · exact .inl ⟨k, hk.1⟩
  refine .inr fun n => ?_
  rcases search α (n + 1) with ⟨p, _, hp⟩ | no
  · exact absurd ((none p (hN p hp)).symm.trans hp.1) Bool.false_ne_true
  · exact no n (Nat.lt_succ_self n)

theorem lpo_of_partialBounded (h : PartialBounded) : LPO := fun α =>
  (h (First α) fun _ _ => First.unique).elim fun _ => lpo_of_bound α

/-- A way of weakening statements in which partial numbers are bounded. -/
structure Bounds (O : Prop → Prop) : Prop where
  unit {p : Prop} : p → O p
  bind {p q : Prop} : O p → (p → O q) → O q
  bound (P : ℕ → Prop) : (∀ m n, P m → P n → m = n) → O (∃ N, ∀ n, P n → n < N)

theorem PartialBounded.bounds (h : PartialBounded) : Bounds fun p => p := ⟨id, fun h k => k h, h⟩

/-- No partial number is unbounded. -/
theorem notNot_bounds : Bounds fun p => ¬ ¬ p where
  unit h k := k h
  bind h k l := h fun p => k p l
  bound P one h := h ⟨0, fun n hn => (h ⟨n + 1, fun m hm => by
    rw [one m n hm hn]; exact Nat.lt_succ_self n⟩).elim⟩

theorem Bounds.all {O : Prop → Prop} (B : Bounds O) (P : ℕ → ℕ → Prop)
    (one : ∀ k m n, P k m → P k n → m = n) (K : ℕ) :
    O (∃ N, ∀ k, k < K → ∀ n, P k n → n < N) := by
  induction K with
  | zero => exact B.unit ⟨0, fun k hk => absurd hk (Nat.not_lt_zero k)⟩
  | succ K ih =>
    refine B.bind ih fun ⟨N, hN⟩ => B.bind (B.bound (P K) (one K)) fun ⟨M, hM⟩ => B.unit ?_
    refine ⟨N + M, fun k hk n hn => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
    · exact Nat.lt_of_lt_of_le (hN k hk n hn) (Nat.le_add_right _ _)
    · exact Nat.lt_of_lt_of_le (hM n hn) (Nat.le_add_left _ _)

/-- If a property holds somewhere, it is not impossible that it holds for a first time. -/
theorem not_not_first {P : ℕ → Prop} {n : ℕ} (h : P n) :
    ¬ ¬ ∃ m, P m ∧ ∀ j, j < m → ¬ P j := by
  intro none
  have all (n : ℕ) : ∀ j, j < n → ¬ P j := by
    induction n with
    | zero => exact fun j hj => absurd hj (Nat.not_lt_zero j)
    | succ n ih =>
      intro j hj hP
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
      exacts [ih j hj hP, none ⟨j, hP, ih⟩]
  exact all (n + 1) n (Nat.lt_succ_self n) h

end Constructive
