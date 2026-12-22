/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Constructive.ListedZeroOne

/-! # When the opens of the coin space are sets of sequences

An open of the space of coins is a set of finite words. It gives a set of sequences: those with
an initial word in the open. This file says what it costs that nothing is lost.

* `hasPoints_iff_fan`: opens are determined by their sequences exactly when Brouwer's fan theorem
  holds. It says that if each sequence meets a set of words, then so do all words of some length.
* `listedHasPoints_iff_fan`: for listed opens the fan theorem is needed for listed sets of words.
  With countable choice this is the fan theorem for decidable sets (`listedFan_iff`).

The fan theorem holds classically and in intuitionistic mathematics. It fails if all sequences are
computable. In that case the space of coins still has its opens and its fair law, but they are not
seen by the sequences.
-/

open SigmaCompleteLattice SigmaSublocale

namespace Constructive
open CoinOpen LowerValuation

/-! ### Initial words -/

/-- The first `n` terms of a sequence. -/
def start (x : ℕ → Bool) : ℕ → List Bool
  | 0 => []
  | n + 1 => start x n ++ [x n]

theorem start_length (x : ℕ → Bool) (n : ℕ) : (start x n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [start, List.length_append, ih]; rfl

theorem start_add (x : ℕ → Bool) (n m : ℕ) : ∃ u, start x (n + m) = start x n ++ u := by
  induction m with
  | zero => exact ⟨[], (List.append_nil _).symm⟩
  | succ m ih =>
    obtain ⟨u, h⟩ := ih
    exact ⟨u ++ [x (n + m)], by rw [← Nat.add_assoc, start, h, List.append_assoc]⟩

/-- The word `w` followed by the sequence `x`. -/
def cat : List Bool → (ℕ → Bool) → ℕ → Bool
  | [], x => x
  | b :: w, x => fun | 0 => b | n + 1 => cat w x n

theorem start_cons (x : ℕ → Bool) (n : ℕ) :
    start x (n + 1) = x 0 :: start (fun k => x (k + 1)) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [start, ih]; rfl

theorem start_cat (w : List Bool) (x : ℕ → Bool) (n : ℕ) :
    start (cat w x) (w.length + n) = w ++ start x n := by
  induction w with
  | nil => rw [List.length_nil, Nat.zero_add]; rfl
  | cons b w ih =>
    rw [List.length_cons, Nat.add_right_comm, start_cons]
    exact congrArg (b :: ·) ih

theorem start_cat_length (w : List Bool) (x : ℕ → Bool) : start (cat w x) w.length = w := by
  have h := start_cat w x 0
  rwa [Nat.add_zero, start, List.append_nil] at h

/-- The sequence has an initial word in the open. -/
def Passes (U : CoinOpen) (x : ℕ → Bool) : Prop := ∃ n, U.mem (start x n)

/-! ### The fan theorem -/

/-- **The fan theorem.** If each sequence meets `A`, then all words of some length are in `A`. -/
def Fan : Prop := ∀ A : List Bool → Prop, Extends A → (∀ x, ∃ n, A (start x n)) →
  ∃ m, ∀ u : List Bool, u.length = m → A u

/-- Opens of the space of coins are compared by their sequences. -/
def HasPoints : Prop := ∀ U V : CoinOpen, (∀ x, Passes U x → Passes V x) → U ≤ V

theorem passes_generate {A : List Bool → Prop} {hA : Extends A} {x : ℕ → Bool} :
    Passes (generate A hA) x ↔ ∃ n, A (start x n) := by
  refine ⟨fun ⟨n, h⟩ => ?_, fun ⟨n, h⟩ => ⟨n, .base h⟩⟩
  obtain ⟨m, hm⟩ := h.depth hA
  obtain ⟨u, hu⟩ := start_add x n m
  refine ⟨n + m, ?_⟩
  rw [hu]
  refine hm u ?_
  have l := start_length x (n + m)
  rw [hu, List.length_append, start_length] at l
  omega

/-- If each sequence through `w` passes through `U`, the fan theorem puts `w` in `U`. -/
theorem mem_of_bar {U : CoinOpen} {w : List Bool}
    (fan : (∀ x, ∃ n, U.mem (w ++ start x n)) →
      ∃ m, ∀ u : List Bool, u.length = m → U.mem (w ++ u))
    (h : ∀ x, Passes U (cat w x)) : U.mem w := by
  obtain ⟨m, hm⟩ := fan fun x => by
    obtain ⟨n, hn⟩ := h x
    obtain ⟨u, hu⟩ := start_add (cat w x) n w.length
    refine ⟨n, ?_⟩
    rw [← start_cat, Nat.add_comm, hu]
    exact U.append u hn
  exact (cover_of_depth hm).le fun _ => id

theorem extends_after (U : CoinOpen) (w : List Bool) : Extends fun v => U.mem (w ++ v) :=
  fun v u h => by
    change U.mem (w ++ (v ++ u))
    rw [← List.append_assoc]
    exact U.append u h

/-- **Opens are determined by their sequences exactly when the fan theorem holds.** -/
theorem hasPoints_iff_fan : HasPoints ↔ Fan := by
  constructor
  · intro h A hA bar
    exact (h ⊤ (generate A hA) (fun x _ => passes_generate.mpr (bar x)) [] trivial).depth hA
  · intro fan U V h w hw
    refine mem_of_bar (fan _ (extends_after V w)) fun x => h _ ⟨w.length, ?_⟩
    rwa [start_cat_length]

/-! ### Listed opens -/

/-- The fan theorem for listed sets of words. -/
def ListedFan : Prop := ∀ A : List Bool → Prop, (∀ w, ListedProp (A w)) → Extends A →
  (∀ x, ∃ n, A (start x n)) → ∃ m, ∀ u : List Bool, u.length = m → A u

/-- Listed opens are compared by their sequences. -/
def ListedHasPoints : Prop :=
  ∀ U V : ListedCoins, (∀ x, Passes U.1 x → Passes V.1 x) → U ≤ V

/-- The fan theorem for decidable sets of words. -/
def DecidableFan : Prop := ∀ d : List Bool → Bool, (∀ x, ∃ n, d (start x n) = true) →
  ∃ m, ∀ x, ∃ n, n ≤ m ∧ d (start x n) = true

/-- **Listed opens are determined by their sequences exactly when the fan theorem holds for listed
sets.** -/
theorem listedHasPoints_iff_fan : ListedHasPoints ↔ ListedFan := by
  constructor
  · intro h A listed hA bar
    let V : ListedCoins := σSup fun n =>
      constListed ⟨(A (word n) : Prop), listed _⟩ ⊓ cylinderListed (word n)
    have base {w : List Bool} (hw : A w) : V.1.mem w := by
      obtain ⟨n, rfl⟩ := word_surjective w
      exact .base ⟨n, hw, trivial, List.prefix_refl _, trivial⟩
    have le : V.1 ≤ generate A hA := by
      refine σSup_le _ _ fun n v hv => .base ?_
      obtain ⟨hn, _, ⟨u, rfl⟩, _⟩ := hv
      exact hA _ u hn
    exact (le [] (h ⊤ V (fun x _ => (bar x).imp fun _ => base) [] trivial)).depth hA
  · intro fan U V h w hw
    refine mem_of_bar (fan _ (fun v => listed_mem V.2 (w ++ v)) (extends_after V.1 w))
      fun x => h _ ⟨w.length, ?_⟩
    rwa [start_cat_length]

theorem take_start (x : ℕ → Bool) {n m : ℕ} (h : n ≤ m) : (start x m).take n = start x n := by
  obtain ⟨k, rfl⟩ := Nat.le.dest h
  obtain ⟨u, hu⟩ := start_add x n k
  rw [hu]
  exact List.take_left' (start_length x n)

/-- The place of a word in the enumeration. -/
def code : List Bool → ℕ
  | [] => 0
  | false :: w => 2 * code w + 1
  | true :: w => 2 * code w + 2

theorem word_code : ∀ w, word (code w) = w
  | [] => by rw [code, word]
  | false :: w => by
    rw [code, word, show 2 * code w / 2 = code w by omega, word_code w,
      show 2 * code w % 2 = 0 by omega]
    rfl
  | true :: w => by
    rw [code, word, show (2 * code w + 1) / 2 = code w by omega, word_code w,
      show (2 * code w + 1) % 2 = 1 by omega]
    rfl

theorem ListedFan.decidable (fan : ListedFan) : DecidableFan := by
  intro d bar
  let A (w : List Bool) : Prop := ∃ n, n ≤ w.length ∧ d (w.take n) = true
  obtain ⟨m, hm⟩ := fan A
    (fun w => .exists_nat fun n => (ListedProp.of_dec (Decidable.em _)).and
      (.of_dec (Decidable.em _)))
    (fun w u ⟨n, hn, h⟩ => ⟨n, by
      rw [List.length_append]; exact Nat.le_trans hn (Nat.le_add_right _ _), by
      rwa [List.take_append_of_le_length hn]⟩)
    fun x => (bar x).imp fun n h => ⟨n, by rw [start_length], by rwa [take_start x (Nat.le_refl n)]⟩
  refine ⟨m, fun x => ?_⟩
  obtain ⟨n, hn, h⟩ := hm (start x m) (start_length x m)
  rw [start_length] at hn
  exact ⟨n, hn, by rwa [take_start x hn] at h⟩

/-- **With countable choice it is enough to know the fan theorem for decidable sets.** -/
theorem listedFan_iff (cc : CountableChoice) : ListedFan ↔ DecidableFan := by
  refine ⟨ListedFan.decidable, fun fan A listed hA bar => ?_⟩
  obtain ⟨α⟩ := cc (fun n => {α : ℕ → Bool // A (word n) ↔ ∃ k, α k = true}) fun n => by
    obtain ⟨α, h⟩ := (listedProp_iff_semidecidable cc).mp (listed (word n))
    exact ⟨⟨α, h⟩⟩
  have key (w : List Bool) : A w ↔ ∃ k, (α (code w)).1 k = true := by
    have h := (α (code w)).2
    exact ⟨fun a => h.mp (by rwa [word_code]), fun k => by have a := h.mpr k; rwa [word_code] at a⟩
  let found (v : List Bool) : Prop :=
    ∃ j, j < v.length + 1 ∧ ∃ k, k < v.length + 1 ∧ (α (code (v.take j))).1 k = true
  obtain ⟨m, hm⟩ := fan (fun v => decide (found v)) fun x => by
    obtain ⟨n, hn⟩ := bar x
    obtain ⟨k, hk⟩ := (key _).mp hn
    refine ⟨n + k, decide_eq_true ⟨n, ?_, k, ?_, ?_⟩⟩
    · rw [start_length]; omega
    · rw [start_length]; omega
    · rwa [take_start x (Nat.le_add_right n k)]
  refine ⟨m, fun u hu => ?_⟩
  obtain ⟨n, hn, h⟩ := hm (cat u fun _ => false)
  obtain ⟨j, _, k, _, h⟩ := of_decide_eq_true h
  have a := hA _ ((start (cat u fun _ => false) n).drop j) ((key _).mpr ⟨k, h⟩)
  rw [List.take_append_drop] at a
  obtain ⟨v, hv⟩ := start_add (cat u fun _ => false) n (m - n)
  rw [Nat.add_sub_cancel' hn, ← hu, start_cat_length] at hv
  rw [hv]
  exact hA _ v a

end Constructive
