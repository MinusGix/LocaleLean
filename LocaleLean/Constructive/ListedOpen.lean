/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Constructive.UniformExit

/-! # Opens that are given by a list of words

An open of the space of coin sequences is *listed* if its words can be found by a search. All
opens that arise from explicit data are of this kind. For them the price of one finite set of
flips drops from boundedness of partial numbers to LPO (`listed_finiteExits_iff`).

The reason is that only the measure of `U` itself has to be known from above
(`finiteExits_of_located`). A located measure gives a number `m` such that the first `m` coins
nearly decide `U`. Using all flips of these `m` coins multiplies the bounds, as in
`AtMost.improve`, but with the same flips everywhere.
-/

open SigmaCompleteLattice SigmaSublocale

namespace Constructive
open CoinOpen LowerReal LowerValuation

/-! ### An open with located measure -/

theorem Many.mono_length {A B : List Bool → Prop} {n : ℕ} {k : ℤ} (h : Many A n k)
    (le : ∀ v : List Bool, v.length = n → A v → B v) : Many B n k := by
  induction n generalizing A B k with
  | zero => exact h.imp id fun h => ⟨h.1, le _ rfl h.2⟩
  | succ n ih =>
    obtain ⟨i, l, e, hi, hl⟩ := h
    exact ⟨i, l, e, ih hi fun v hv => le _ (congrArg Nat.succ hv),
      ih hl fun v hv => le _ (congrArg Nat.succ hv)⟩

/-- The part of an open that is decided by the first `m` coins. -/
def level (U : CoinOpen) (m : ℕ) : CoinOpen :=
  σSup fun n => piece (U.mem (word n) ∧ (word n).length = m) (word n) ⊤

theorem level_le (U : CoinOpen) (m : ℕ) : level U m ≤ U := by
  refine σSup_le _ _ fun n v h => ?_
  obtain ⟨u, rfl⟩ := h.2.1
  exact U.append u h.1.1

theorem mem_level {U : CoinOpen} {v : List Bool} (h : U.mem v) : (level U v.length).mem v := by
  obtain ⟨n, rfl⟩ := word_surjective v
  exact .base ⟨n, ⟨h, rfl⟩, List.prefix_refl _, trivial⟩

theorem level_inf_allFlips_le (U A : CoinOpen) (m : ℕ) :
    level U m ⊓ allFlips m A ≤ improve U A := by
  rw [level, SigmaFrame.σSup_inf_eq]
  refine σSup_le_σSup fun n v h => ?_
  obtain ⟨⟨⟨hU, hm⟩, hp, _⟩, hA⟩ := h
  exact ⟨hU, hp, by rw [hm]; exact hA⟩

/-- An open of located measure is nearly decided by finitely many coins. -/
theorem exists_level {U : CoinOpen} (loc : (fair U).Located) (n : ℕ) :
    ∃ m, fair U ≤ fair (level U m) + tiny n := by
  obtain ⟨j, hj, hj'⟩ := loc.near (fair_finite.bounded U) (n + 1)
  obtain ⟨m, c, hc, h⟩ := hj
  refine ⟨n + 1 + m, le_add_tiny hj' ⟨m, c, hc, h.mono_length fun v hv hU => ?_⟩⟩
  rw [← hv]
  exact mem_level hU

theorem stays_comp {X ι : Type*} [SigmaFrame X] {a : ι → X →σ X} (act : IsActing a) (U : X)
    (i : ι) (l : List ι) : ∃ l' : List ι, stays a U l' = a i (stays a U l) := by
  induction l with
  | nil => exact ⟨[], (map_top (a i)).symm⟩
  | cons j l ih =>
    obtain ⟨l', h⟩ := ih
    obtain ⟨k, hk⟩ := act.comp i j
    exact ⟨k :: l', by rw [stays, stays, map_inf, h, hk]⟩

/-- Applying finitely many further flips still gives a finite list. -/
theorem exists_stays_allFlips (U : CoinOpen) (l : List (List Bool)) (m : ℕ) :
    ∃ l', stays flips U l' ≤ allFlips m (stays flips U l) := by
  have key (L : List (List Bool)) : ∃ l', ∀ s ∈ L,
      stays flips U l' ≤ flips s (stays flips U l) := by
    induction L with
    | nil => exact ⟨[], fun s hs => absurd hs List.not_mem_nil⟩
    | cons t L ih =>
      obtain ⟨l1, h1⟩ := ih
      obtain ⟨l2, h2⟩ := stays_comp flips_acting U t l
      refine ⟨l2 ++ l1, fun s hs => ?_⟩
      rw [stays_append]
      rcases List.mem_cons.mp hs with rfl | hs
      exacts [inf_le_left.trans h2.le, inf_le_right.trans (h1 s hs)]
  obtain ⟨l', h⟩ := key (words m)
  exact ⟨l', fun v hv s hs => h s (mem_words hs) v hv⟩

theorem not_lt_add_tiny {x y : LowerReal} {N : ℕ} {b : ℤ} (hy : ¬ y.lt N b)
    (h : x ≤ y + tiny (N + 1)) : ¬ x.lt (N + 1) (2 * b + 1) := by
  intro hx
  obtain ⟨m, a, c, ha, hc, e⟩ := h _ _ hx
  change c * 2 ^ (N + 1) < 2 ^ (N + 1 + m) at hc
  rw [show (2 : ℤ) ^ (N + 1 + m) = 2 ^ m * 2 ^ (N + 1) by ring] at hc
  have hc : c < 2 ^ m := Int.lt_of_mul_lt_mul_right hc (Int.le_of_lt (two_pow_pos _))
  refine hy ((y.lift N (1 + m) b).mpr (recast (y.down ha ?_) (by omega) rfl))
  rw [Int.add_mul, Int.one_mul] at e
  rw [show b * 2 ^ (1 + m) = 2 * b * 2 ^ m by ring]
  omega

/-- The bound for `U` and any bound for finitely many flips can be multiplied, with a small
loss, by adding finitely many flips. -/
theorem exists_stays_atMost {U : CoinOpen} (loc : (fair U).Located) {m : ℕ} {q : ℤ}
    (hU : AtMost U.mem m q) (k : ℕ) :
    ∃ l, AtMost (stays flips U l).mem ((m + 1) * k) ((2 * q + 1) ^ k) := by
  induction k with
  | zero =>
    refine ⟨[], ?_⟩
    rw [Nat.mul_zero, Int.pow_zero]
    exact not_fair_lt.mp (fair_top_le 0)
  | succ k ih =>
    obtain ⟨l, hl⟩ := ih
    obtain ⟨r, hr⟩ := exists_level loc ((m + 1) * k + m + 1)
    obtain ⟨l', hl'⟩ := exists_stays_allFlips U l r
    refine ⟨[] :: l', ?_⟩
    let A := stays flips U l
    let S := stays flips U ([] :: l')
    have SU : S ≤ U := inf_le_left
    have SA : S ≤ allFlips r A := inf_le_right.trans hl'
    have le : fair S ≤ fair (improve U A) + tiny ((m + 1) * k + m + 1) := by
      refine le_of_add_le_add_left (fair_finite.bounded (level U r)) ?_
      calc fair (level U r) + fair S
          = fair (level U r ⊔ S) + fair (level U r ⊓ S) := fair.modular _ _
        _ ≤ (fair (level U r) + tiny ((m + 1) * k + m + 1)) + fair (improve U A) :=
            LowerReal.add_mono ((fair.mono (sup_le (level_le U r) SU)).trans hr)
              (fair.mono ((inf_le_inf_left _ SA).trans (level_inf_allFlips_le U A r)))
        _ ≤ fair (level U r) + (tiny ((m + 1) * k + m + 1) + fair (improve U A)) :=
            add_assoc_le _ _ _
        _ ≤ _ := LowerReal.add_mono le_rfl (add_comm_le _ _)
    have big := not_lt_add_tiny (not_fair_lt.mpr (hU.improve hl)) le
    refine not_fair_lt.mp fun h => big (recast (LowerReal.down _ h ?_) (by ring) rfl)
    have : (0 : ℤ) < (2 * q + 1) ^ k := Int.pow_pos (by have := hU.nonneg; omega)
    rw [Int.pow_succ, Int.mul_add, Int.mul_one, show 2 * ((2 * q + 1) ^ k * q) =
      (2 * q + 1) ^ k * (2 * q) by ring]
    omega

/-- **If the measure of `U` is located then finitely many flips leave `U`.** Only the measure
of `U` itself has to be known from above. -/
theorem finiteExits_of_located {U : CoinOpen} (less : LessThanFull fair U)
    (loc : (fair U).Located) : FiniteExits fair flips U := by
  obtain ⟨m, q, hq, hU⟩ := lessThanFull_fair.mp less
  intro n
  have q0 := hU.nonneg
  obtain ⟨k, hk⟩ := pow_small (m := m + 1) (q := 2 * q + 1) (by omega)
    (by rw [Int.pow_succ]; omega) n
  obtain ⟨l, hl⟩ := exists_stays_atMost loc hU k
  refine ⟨l, not_fair_lt.mpr fun r c h => le_of_mul_two_pow_le (m := (m + 1) * k) ?_⟩
  have e := mul_two_pow_le (hl r c h) n
  have f := mul_two_pow_le hk r
  calc c * 2 ^ n * 2 ^ ((m + 1) * k) = c * 2 ^ ((m + 1) * k) * 2 ^ n := by ring
    _ ≤ (2 * q + 1) ^ k * 2 ^ r * 2 ^ n := e
    _ = (2 * q + 1) ^ k * 2 ^ n * 2 ^ r := by ring
    _ ≤ 2 ^ ((m + 1) * k) * 2 ^ r := f
    _ = 1 * 2 ^ r * 2 ^ ((m + 1) * k) := by ring

/-! ### Listed opens -/

/-- The words of the open can be found by a search. -/
def Listed (U : CoinOpen) : Prop :=
  ∃ α : ℕ → List Bool → Bool, ∀ w, U.mem w ↔ ∃ n, α n w = true

/-- The number of words of length `n` with a decidable property. -/
def count : (List Bool → Bool) → ℕ → ℤ
  | f, 0 => if f [] = true then 1 else 0
  | f, n + 1 => count (fun v => f (false :: v)) n + count (fun v => f (true :: v)) n

theorem many_iff_count {f : List Bool → Bool} {n : ℕ} {k : ℤ} :
    Many (fun v => f v = true) n k ↔ k ≤ count f n := by
  induction n generalizing f k with
  | zero =>
    rw [Many, count]
    cases e : f [] with
    | true =>
      rw [ite_eq_left rfl]
      exact ⟨fun h => by rcases h with h | h <;> omega, fun h => .inr ⟨h, rfl⟩⟩
    | false =>
      rw [ite_eq_right Bool.false_ne_true]
      exact ⟨fun h => h.elim id fun h => absurd h.2 Bool.false_ne_true, .inl⟩
  | succ n ih =>
    rw [Many, count]
    constructor
    · rintro ⟨i, j, e, hi, hj⟩
      have := ih.mp hi
      have := ih.mp hj
      omega
    · exact fun h => ⟨_, _, h, ih.mpr (Int.le_refl _), ih.mpr (Int.le_refl _)⟩

/-- Something found among the first `n` values. -/
def found (α : ℕ → Bool) : ℕ → Bool
  | 0 => false
  | n + 1 => found α n || α n

theorem found_iff {α : ℕ → Bool} {n : ℕ} : found α n = true ↔ ∃ k, k < n ∧ α k = true := by
  induction n with
  | zero => exact ⟨fun h => absurd h Bool.false_ne_true, fun ⟨k, h, _⟩ => absurd h
      (Nat.not_lt_zero k)⟩
  | succ n ih =>
    rw [found, Bool.or_eq_true, ih]
    constructor
    · rintro (⟨k, hk, h⟩ | h)
      exacts [⟨k, Nat.lt_succ_of_lt hk, h⟩, ⟨n, Nat.lt_succ_self n, h⟩]
    · rintro ⟨k, hk, h⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hk | rfl
      exacts [.inl ⟨k, hk, h⟩, .inr h]

/-- For a listed open, "the measure is above this fraction" can be found by a search. -/
theorem Listed.search {U : CoinOpen} (h : Listed U) (n : ℕ) (k : ℤ) :
    ∃ β : ℕ → Bool, (fair U).lt n k ↔ ∃ i, β i = true := by
  obtain ⟨α, hα⟩ := h
  let stage (i : ℕ) (w : List Bool) : Bool := found (fun j => α j w) i
  refine ⟨fun i => found (fun m => decide (k * 2 ^ m < count (stage i) (n + m))) i, ?_⟩
  constructor
  · rintro ⟨m, c, hc, l⟩
    obtain ⟨i, hi⟩ := Many.of_exists (f := fun i v => stage i v = true) (fun i j le v hv => by
        obtain ⟨r, hr, h⟩ := found_iff.mp hv
        exact found_iff.mpr ⟨r, Nat.lt_of_lt_of_le hr le, h⟩)
      (l.mono fun v hv => by
        obtain ⟨r, hr⟩ := (hα v).mp hv
        exact ⟨r + 1, found_iff.mpr ⟨r, Nat.lt_succ_self r, hr⟩⟩)
    refine ⟨i + (m + 1), found_iff.mpr ⟨m, by omega, decide_eq_true ?_⟩⟩
    refine Int.lt_of_lt_of_le hc (many_iff_count.mp (hi.mono fun v hv => ?_))
    obtain ⟨r, hr, h⟩ := found_iff.mp hv
    exact found_iff.mpr ⟨r, by omega, h⟩
  · rintro ⟨i, hi⟩
    obtain ⟨m, _, h⟩ := found_iff.mp hi
    refine ⟨m, _, of_decide_eq_true h, (many_iff_count.mpr (Int.le_refl _)).mono fun v hv => ?_⟩
    obtain ⟨r, _, h⟩ := found_iff.mp hv
    exact (hα v).mpr ⟨r, h⟩

theorem Listed.located (lpo : LPO) {U : CoinOpen} (h : Listed U) : (fair U).Located := by
  intro n k
  obtain ⟨β, hβ⟩ := h.search n k
  rcases lpo β with yes | no
  · exact .inl (hβ.mpr yes)
  · refine .inr fun l => ?_
    obtain ⟨i, hi⟩ := hβ.mp ((fair U).down l (by omega))
    exact Bool.false_ne_true ((no i).symm.trans hi)

/-- Decide whether coin `n` is heads. -/
def headsAt : ℕ → List Bool → Bool
  | _, [] => false
  | 0, b :: _ => b
  | n + 1, _ :: w => headsAt n w

theorem headsAt_iff {n : ℕ} {w : List Bool} : headsAt n w = true ↔ Heads n w := by
  induction n generalizing w with
  | zero => cases w <;> exact ⟨fun h => by first | exact h | exact absurd h Bool.false_ne_true,
      fun h => by first | exact h | exact h.elim⟩
  | succ n ih => cases w with
    | nil => exact ⟨fun h => absurd h Bool.false_ne_true, fun h => h.elim⟩
    | cons b w => exact ih

theorem listed_firstHeads (α : ℕ → Bool) : Listed (partialHeads (First α)) := by
  refine ⟨fun n w => (α n && !found α n) && headsAt n w, fun w => exists_congr fun n => ?_⟩
  rw [Bool.and_eq_true, Bool.and_eq_true, headsAt_iff]
  refine and_congr_left' (and_congr_right' ?_)
  constructor
  · intro h
    cases e : found α n with
    | false => rfl
    | true =>
      obtain ⟨k, hk, hα⟩ := found_iff.mp e
      exact absurd ((h k hk).symm.trans hα) Bool.false_ne_true
  · intro h k hk
    cases e : α k with
    | false => rfl
    | true =>
      rw [found_iff.mpr ⟨k, hk, e⟩] at h
      exact absurd h Bool.false_ne_true

/-- **For listed opens the price of finite sets of flips is exactly LPO.** -/
theorem listed_finiteExits_iff :
    (∀ U, Listed U → LessThanFull fair U → FiniteExits fair flips U) ↔ LPO := by
  refine ⟨fun h α => ?_, fun lpo U hU less => finiteExits_of_located less (hU.located lpo)⟩
  obtain ⟨N, hN⟩ := bounded_of_finiteExits
    (h _ (listed_firstHeads α) (partialHeads_lessThanFull fun _ _ => First.unique))
  exact lpo_of_bound α hN

end Constructive
