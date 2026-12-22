/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Constructive.FiniteExit
import LocaleLean.Constructive.Kolmogorov

/-! # The price of one finite set of flips

Every open of less than full measure can be left by flipping coins, if the flips
may depend on the word seen so far (`LowerValuation.exits_flips`). Classically a
single finite set of flips also suffices for each precision. Without choice this
stronger statement is equivalent to a principle: *partial numbers are bounded*
(`finiteExits_iff`). It implies LPO (`lpo_of_finiteExits`).

The open used for a partial number `P` says "coin number `n` is heads, where `n` is the
number in `P`". Its measure is at most one half. To leave it one flips coin `n`, and `n` is
known as soon as one is inside. A finite set of flips chosen in advance bounds `n`.

The same principle is the price for all spaces and all finite valuations
(`finiteExits_all_iff`), so coins are already the hardest case.
-/

open SigmaCompleteLattice SigmaSublocale

namespace Constructive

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

/-- "The coin at the place given by the partial number `P` is heads." -/
def partialHeads (P : ℕ → Prop) : CoinOpen where
  mem w := ∃ n, P n ∧ Heads n w
  append u h := h.imp fun _ h => ⟨h.1, h.2.append u⟩
  glue h := (h false).imp fun _ h => ⟨h.1, h.2.of_concat_false⟩

/-- Its measure is at most one half, whatever is known about `P`. -/
theorem partialHeads_lessThanFull {P : ℕ → Prop} (one : ∀ m n, P m → P n → m = n) :
    LowerValuation.LessThanFull fair (partialHeads P) := by
  refine LowerValuation.lessThanFull_fair.mpr ⟨1, 1, by decide, fun n c h => ?_⟩
  rw [Int.one_mul, Int.pow_one]
  have h' : Many (fun v => False ∨ (partialHeads P).mem v) n c := h.mono fun _ => .inr
  rcases h'.or_split with ⟨_, p, hp, _⟩ | h'
  · refine many_heads_le (p := p) (h.mono ?_)
    rintro v ⟨q, hq, hv⟩
    rwa [one p q hp hq]
  · have := h'.empty fun _ => id
    have := two_pow_pos n
    omega

/-- The length of the longest word in a list. -/
def maxLength : List (List Bool) → ℕ
  | [] => 0
  | s :: l => s.length + maxLength l

theorem heads_stays {P : ℕ → Prop} {n : ℕ} (h : P n) {w : List Bool} (hw : Heads n w)
    (l : List (List Bool)) (hl : maxLength l ≤ n) :
    (LowerValuation.stays flips (partialHeads P) l).mem w := by
  induction l with
  | nil => trivial
  | cons s l ih =>
    rw [maxLength] at hl
    exact ⟨⟨n, h, hw.flip (by omega)⟩, ih (by omega)⟩

/-- A finite set of flips that leaves the open bounds the partial number. -/
theorem bounded_of_finiteExits {P : ℕ → Prop}
    (h : LowerValuation.FiniteExits fair flips (partialHeads P)) : ∃ N, ∀ n, P n → n < N := by
  obtain ⟨l, hl⟩ := h 2
  refine ⟨maxLength l, fun n hn => Nat.lt_of_not_le fun le => ?_⟩
  have k := not_fair_lt.mp hl _ _ ((many_heads n).mono fun w hw => heads_stays hn hw l le)
  rw [Int.pow_succ] at k
  have := two_pow_pos n
  omega

/-- **The price of finite sets of flips.** They suffice for all opens of less than full measure
exactly when partial numbers are bounded. -/
theorem finiteExits_iff :
    (∀ U, LowerValuation.LessThanFull fair U → LowerValuation.FiniteExits fair flips U) ↔
      PartialBounded :=
  ⟨fun h _ one => bounded_of_finiteExits (h _ (partialHeads_lessThanFull one)),
    fun pb _ less => (LowerValuation.exits_flips less).finiteExits_of_bounded pb fair_finite⟩

/-- **The price is the same for all spaces.** -/
theorem finiteExits_all_iff :
    (∀ (X ι : Type) [SigmaFrame X] (μ : LowerValuation X) (a : ι → X →σ X) (U : X), μ.Finite →
      LowerValuation.Exits μ a U → LowerValuation.FiniteExits μ a U) ↔ PartialBounded :=
  ⟨fun h => finiteExits_iff.mp fun U less =>
      h _ _ fair flips U fair_finite (LowerValuation.exits_flips less),
    fun pb _ _ _ _ _ _ fin h => h.finiteExits_of_bounded pb fin⟩

/-- For each open of less than full measure and each precision, it is absurd that no finite set
of flips suffices. -/
theorem not_not_finite_flips {U : CoinOpen} (less : LowerValuation.LessThanFull fair U) (n : ℕ) :
    ¬ ¬ ∃ l, LowerValuation.Small fair n (LowerValuation.stays flips U l) :=
  (LowerValuation.exits_flips less).not_not_finite fair_finite n

/-- **Finite sets of flips would decide every binary sequence.** -/
theorem lpo_of_finiteExits
    (h : ∀ U, LowerValuation.LessThanFull fair U → LowerValuation.FiniteExits fair flips U) :
    LPO := lpo_of_partialBounded (finiteExits_iff.mp h)

end Constructive
