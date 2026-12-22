/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Constructive.CoinPoints
import LocaleLean.Constructive.ExitStrategy

/-! # Kolmogorov's zero-one law without choice

Finitely many coins are flipped by adding a fixed word (`flips`). A sublocale
of the space of coin sequences that is stable under all these flips and has less
than full measure is null (`tail_zero_one`). The sublocale is arbitrary. No
choice is used, and the measures of opens are only known from below.

The proof improves a neighbourhood step by step. Suppose the sublocale is inside
`U` and `A`. Inside a word `w` of `U`, with `n` letters, use all flips of the first
`n` coins to replace `A` by the sequences whose `2 ^ n` flips are all in `A`. The
result is `improve U A`, and its measure is at most the product of the bounds for
`U` and `A` (`AtMost.improve`). The number of coins to flip depends on `w`. This
cannot be avoided; see `LocaleLean.Constructive.UniformExit`.
-/

open SigmaCompleteLattice SigmaSublocale

namespace Constructive
open CoinOpen

/-- Flip the coins at which `s` has the letter `true`. -/
def flip : List Bool → List Bool → List Bool
  | [], w => w
  | _ :: _, [] => []
  | b :: s, c :: w => xor b c :: flip s w

theorem flip_nil (s : List Bool) : flip s [] = [] := by cases s <;> rfl

theorem flip_append (s w u : List Bool) :
    flip s (w ++ u) = flip s w ++ flip (s.drop w.length) u := by
  induction w generalizing s with
  | nil => rw [flip_nil]; rfl
  | cons c w ih =>
    cases s with
    | nil => rfl
    | cons b s => exact congrArg (_ :: ·) (ih s)

theorem flip_single (s : List Bool) : ∃ d, ∀ b, flip s [b] = [xor d b] := by
  cases s with
  | nil => exact ⟨false, fun b => by rw [Bool.false_xor]; rfl⟩
  | cons d s => exact ⟨d, fun b => by rw [flip, flip_nil]⟩

theorem flip_concat (s w : List Bool) : ∃ d, ∀ b, flip s (w ++ [b]) = flip s w ++ [xor d b] := by
  obtain ⟨d, hd⟩ := flip_single (s.drop w.length)
  exact ⟨d, fun b => by rw [flip_append, hd]⟩

theorem xor_cancel (d b : Bool) : xor d (xor d b) = b := by cases d <;> cases b <;> rfl

/-- The word for flipping first by `s` and then by `t`. -/
def addWord : List Bool → List Bool → List Bool
  | [], t => t
  | b :: s, [] => b :: s
  | b :: s, c :: t => xor c b :: addWord s t

theorem flip_addWord (s t w : List Bool) : flip (addWord s t) w = flip t (flip s w) := by
  induction w generalizing s t with
  | nil => rw [flip_nil, flip_nil, flip_nil]
  | cons a w ih =>
    cases s with
    | nil => rfl
    | cons b s =>
      cases t with
      | nil => rfl
      | cons c t => 
        change xor (xor c b) a :: _ = xor c (xor b a) :: _
        rw [Bool.xor_assoc, ih s t]

theorem cover_flip {A : List Bool → Prop} {s w : List Bool} :
    Cover A (flip s w) ↔ Cover (fun v => A (flip s v)) w := by
  constructor
  · intro h
    generalize e : flip s w = v at h
    induction h generalizing w with
    | base h => exact .base (e ▸ h)
    | glue _ ih =>
      obtain ⟨d, hd⟩ := flip_concat s w
      exact .glue fun b => ih (xor d b) (by rw [hd, e])
  · intro h
    induction h with
    | base h => exact .base h
    | @glue w _ ih =>
      obtain ⟨d, hd⟩ := flip_concat s w
      refine .glue fun b => ?_
      have k := ih (xor d b)
      rwa [hd, xor_cancel] at k

/-- Flipping coins, as a map of the space of coin sequences. -/
def flips (s : List Bool) : CoinOpen →σ CoinOpen where
  toFun U :=
    { mem w := U.mem (flip s w)
      append := fun {w} u h => by rw [flip_append]; exact U.append _ h
      glue := fun {w} h => by
        obtain ⟨d, hd⟩ := flip_concat s w
        refine U.glue fun b => ?_
        have k := h (xor d b)
        rwa [hd, xor_cancel] at k }
  map_inf' _ _ := rfl
  map_top' := rfl
  map_bot' := rfl
  map_σSup' f := by
    apply CoinOpen.ext
    funext w
    exact propext cover_flip

theorem flips_acting : IsActing flips :=
  ⟨⟨[], fun _ => rfl⟩, fun s t => ⟨addWord s t, fun U => CoinOpen.ext <| funext fun w =>
    congrArg U.mem (flip_addWord s t w)⟩⟩

/-! ### All flips of the first coins -/

/-- The words of length `n`. -/
def words : ℕ → List (List Bool)
  | 0 => [[]]
  | n + 1 => (words n).map (false :: ·) ++ (words n).map (true :: ·)

theorem mem_words {n : ℕ} : ∀ {w : List Bool}, w.length = n → w ∈ words n := by
  induction n with
  | zero =>
    intro w h
    rw [List.eq_nil_of_length_eq_zero h]
    exact List.mem_singleton.mpr rfl
  | succ n ih =>
    intro w h
    cases w with
    | nil => exact absurd h (Nat.succ_ne_zero n).symm
    | cons b w =>
      have k := ih (Nat.succ.inj h)
      cases b with
      | false => exact List.mem_append.mpr (.inl (List.mem_map.mpr ⟨w, k, rfl⟩))
      | true => exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨w, k, rfl⟩))

/-- The sequences whose flips by words of length `n` are all in `A`. -/
def allFlips (n : ℕ) (A : CoinOpen) : CoinOpen where
  mem v := ∀ s : List Bool, s.length = n → A.mem (flip s v)
  append u h s hs := (flips s A).append u (h s hs)
  glue h s hs := (flips s A).glue fun b => h b s hs

theorem rel_allFlips {Z : SigmaSublocale CoinOpen} (st : Stable flips Z) {A : CoinOpen}
    (h : Z.rel ⊤ A) (n : ℕ) : Z.rel ⊤ (allFlips n A) := by
  rw [← le_openSub_iff] at h ⊢
  refine (?_ : Z ≤ openSub (LowerValuation.stays flips A (words n))).trans (openSub_mono ?_)
  · induction words n with
    | nil => rw [LowerValuation.stays, openSub_top]; exact le_top
    | cons s l ih =>
      rw [LowerValuation.stays, openSub_inf]
      exact le_inf (st.le_openSub h s) ih
  · intro v hv s hs
    have k := mem_words hs
    revert k hv
    induction words n with
    | nil => exact fun _ k => absurd k List.not_mem_nil
    | cons t l ih =>
      intro hv k
      rcases List.mem_cons.mp k with rfl | k
      exacts [hv.1, ih hv.2 k]

/-- The improved neighbourhood. -/
def improve (U A : CoinOpen) : CoinOpen :=
  σSup fun n => piece (U.mem (word n)) (word n) (allFlips (word n).length A)

/-- Inside `U`, each word of `U` can be given its own neighbourhood of `Z`. -/
theorem rel_pieces {Z : SigmaSublocale CoinOpen} {U : CoinOpen} (hU : Z.rel ⊤ U)
    {B : ℕ → CoinOpen} (hB : ∀ n, Z.rel ⊤ (B n)) :
    Z.rel ⊤ (σSup fun n => piece (U.mem (word n)) (word n) (B n)) := by
  refine Z.trans hU ?_
  conv => arg 2; rw [eq_σSup_piece U]
  refine Z.σSup_congr fun n => ?_
  have k := Z.inf_congr (Z.refl (piece (U.mem (word n)) (word n) ⊤)) (hB n)
  rw [inf_top_eq] at k
  have e : piece (U.mem (word n)) (word n) ⊤ ⊓ B n = piece (U.mem (word n)) (word n) (B n) :=
    le_antisymm (fun _ h => ⟨h.1.1, h.1.2.1, h.2⟩) fun _ h => ⟨⟨h.1, h.2.1, trivial⟩, h.2.2⟩
  rwa [e] at k

theorem rel_improve {Z : SigmaSublocale CoinOpen} (st : Stable flips Z) {U A : CoinOpen}
    (hU : Z.rel ⊤ U) (hA : Z.rel ⊤ A) : Z.rel ⊤ (improve U A) :=
  rel_pieces hU fun _ => rel_allFlips st hA _

/-! ### The measure of the improved neighbourhood -/

/-- The measure of the set is at most `q / 2 ^ m`. -/
def AtMost (A : List Bool → Prop) (m : ℕ) (q : ℤ) : Prop :=
  ∀ n c, Many A n c → c * 2 ^ m ≤ q * 2 ^ n

theorem exists_flip_id (n : ℕ) : ∃ s : List Bool, s.length = n ∧ ∀ v, flip s v = v := by
  induction n with
  | zero => exact ⟨[], rfl, fun _ => rfl⟩
  | succ n ih =>
    obtain ⟨s, hs, h⟩ := ih
    refine ⟨false :: s, congrArg Nat.succ hs, fun v => ?_⟩
    cases v with
    | nil => rfl
    | cons b v => rw [flip, Bool.false_xor, h]

/-- The words that extend some `w` in `U` and whose flips in the first letters,
as many as `w` has, are all in `A`. -/
def Improved (U A : List Bool → Prop) (v : List Bool) : Prop :=
  ∃ w, w <+: v ∧ U w ∧ ∀ s : List Bool, s.length = w.length → A (flip s v)

theorem Improved.le {U A : List Bool → Prop} {v : List Bool} (h : Improved U A v) : A v := by
  obtain ⟨w, _, _, h⟩ := h
  obtain ⟨s, hs, id⟩ := exists_flip_id w.length
  have k := h s hs
  rwa [id] at k

theorem AtMost.both {A : List Bool → Prop} {m : ℕ} {q : ℤ} (h : AtMost A m q) :
    AtMost (fun v => A (false :: v) ∧ A (true :: v)) m q := by
  intro n c l
  have k := h (n + 1) (2 * c)
    ⟨c, c, by omega, l.mono fun _ => And.left, l.mono fun _ => And.right⟩
  rw [Int.pow_succ, Int.mul_assoc, ← Int.mul_assoc q] at k
  omega

theorem Improved.cons {U A : List Bool → Prop} {b : Bool} {v : List Bool}
    (h : Improved U A (b :: v)) :
    Improved (fun v => U (b :: v)) (fun v => A (false :: v) ∧ A (true :: v)) v ∨ U [] := by
  obtain ⟨w, hw, hU, h⟩ := h
  cases w with
  | nil => exact .inr hU
  | cons c w =>
    obtain ⟨rfl, hw'⟩ := List.cons_prefix_cons.mp hw
    refine .inl ⟨w, hw', hU, fun s hs => ?_⟩
    have k0 := h (c :: s) (congrArg Nat.succ hs)
    have k1 := h ((!c) :: s) (congrArg Nat.succ hs)
    rw [flip] at k0 k1
    cases c with
    | false => exact ⟨k0, k1⟩
    | true => exact ⟨k0, k1⟩

/-- For each group of improved words of a given length there is a group of words
in `U` that is at least as large in proportion. -/
theorem many_improved {U A : List Bool → Prop} (hU : Extends U) {m : ℕ} {q : ℤ}
    (hA : AtMost A m q) {n : ℕ} {c : ℤ} (h : Many (Improved U A) n c) :
    ∃ a, Many U n a ∧ c * 2 ^ m ≤ q * a := by
  induction n generalizing U A c with
  | zero =>
    rcases h with h | ⟨h, l⟩
    · refine ⟨0, .inl (Int.le_refl _), ?_⟩
      have := mul_two_pow_le h m
      rw [Int.mul_zero]
      omega
    · have k := hA 0 c (.inr ⟨h, l.le⟩)
      obtain ⟨w, hw, hU, _⟩ := l
      rw [List.prefix_nil.mp hw] at hU
      exact ⟨1, .inr ⟨Int.le_refl _, hU⟩, k⟩
  | succ n ih =>
    have full (h0 : U []) : ∃ a, Many U (n + 1) a ∧ c * 2 ^ m ≤ q * a :=
      ⟨_, .all fun v _ => hU [] v h0, hA _ _ (h.mono fun _ => Improved.le)⟩
    obtain ⟨i, j, e, hi, hj⟩ := h
    rcases (hi.mono fun _ => Improved.cons).or_split with ⟨_, h0⟩ | hi
    · exact full h0
    rcases (hj.mono fun _ => Improved.cons).or_split with ⟨_, h0⟩ | hj
    · exact full h0
    obtain ⟨a, ha, ea⟩ := ih (hU.cons false) hA.both hi
    obtain ⟨b, hb, eb⟩ := ih (hU.cons true) hA.both hj
    refine ⟨a + b, ⟨a, b, Int.le_refl _, ha, hb⟩, ?_⟩
    have := mul_two_pow_le e m
    rw [Int.add_mul] at this
    rw [Int.mul_add]
    omega

theorem AtMost.nonneg {A : List Bool → Prop} {m : ℕ} {q : ℤ} (h : AtMost A m q) : 0 ≤ q := by
  have := h 0 0 (.inl (Int.le_refl _))
  rwa [Int.zero_mul, Int.pow_zero, Int.mul_one] at this

/-- **The bounds multiply.** -/
theorem AtMost.improve {U A : CoinOpen} {m n : ℕ} {p q : ℤ} (hU : AtMost U.mem n p)
    (hA : AtMost A.mem m q) : AtMost (improve U A).mem (m + n) (q * p) := by
  intro r c h
  have hB : Extends (Improved U.mem A.mem) := by
    rintro v u ⟨w, hw, hw', h⟩
    exact ⟨w, hw.trans (List.prefix_append v u), hw', fun s hs =>
      (flips s A).append u (h s hs)⟩
  have h' : Many (Cover (Improved U.mem A.mem)) r c := by
    refine h.mono fun v hv => ?_
    change Cover _ v at hv
    exact hv.le (U := generate _ hB) fun w ⟨i, h1, h2, h3⟩ => .base ⟨word i, h2, h1, h3⟩
  obtain ⟨d, hd⟩ := h'.of_cover hB
  obtain ⟨a, ha, e⟩ := many_improved U.extends_mem hA hd
  have k := hU _ _ ha
  have e1 := mul_two_pow_le e n
  have e2 := Int.mul_le_mul_of_nonneg_left k hA.nonneg
  refine le_of_mul_two_pow_le (m := d) ?_
  calc c * 2 ^ (m + n) * 2 ^ d = c * 2 ^ d * 2 ^ m * 2 ^ n := by ring
    _ ≤ q * a * 2 ^ n := e1
    _ = q * (a * 2 ^ n) := by ring
    _ ≤ q * (p * 2 ^ (r + d)) := e2
    _ = q * p * 2 ^ r * 2 ^ d := by ring

/-- Repeated improvement, starting from the whole space. -/
def iterate (U : CoinOpen) : ℕ → CoinOpen
  | 0 => ⊤
  | k + 1 => improve U (iterate U k)

theorem rel_iterate {Z : SigmaSublocale CoinOpen} (st : Stable flips Z) {U : CoinOpen}
    (hU : Z.rel ⊤ U) (k : ℕ) : Z.rel ⊤ (iterate U k) := by
  induction k with
  | zero => exact Z.refl _
  | succ k ih => exact rel_improve st hU ih

theorem atMost_iterate {U : CoinOpen} {m : ℕ} {q : ℤ} (hU : AtMost U.mem m q) (k : ℕ) :
    AtMost (iterate U k).mem (m * k) (q ^ k) := by
  induction k with
  | zero =>
    have := not_fair_lt.mp (fair_top_le 0)
    rw [Nat.mul_zero, Int.pow_zero]
    exact this
  | succ k ih =>
    rw [Nat.mul_succ, Int.pow_succ]
    exact hU.improve ih

/-! ### Powers become small -/

theorem bernoulli (x k : ℕ) : x ^ k * (x + k) ≤ (x + 1) ^ k * x := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    have h := Nat.mul_le_mul_right (x + 1) ih
    calc x ^ (k + 1) * (x + (k + 1)) = x ^ k * (x * x + x * k + x) := by ring
      _ ≤ x ^ k * (x * x + x * k + x + k) := Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
      _ = x ^ k * (x + k) * (x + 1) := by ring
      _ ≤ (x + 1) ^ k * x * (x + 1) := h
      _ = (x + 1) ^ (k + 1) * x := by ring

theorem two_mul_pow_le (x : ℕ) : 2 * x ^ (x + 1) ≤ (x + 1) ^ (x + 1) := by
  cases x with
  | zero => decide
  | succ x =>
    have h := bernoulli (x + 1) (x + 1 + 1)
    refine Nat.le_of_mul_le_mul_right (Nat.le_trans ?_ h) (Nat.succ_pos x)
    rw [Nat.mul_right_comm, Nat.mul_comm]
    exact Nat.mul_le_mul_left _ (by omega)

theorem pow_small {m : ℕ} {q : ℤ} (h0 : 0 ≤ q) (h : q < 2 ^ m) (n : ℕ) :
    ∃ k, q ^ k * 2 ^ n ≤ 2 ^ (m * k) := by
  obtain ⟨x, rfl⟩ := Int.eq_ofNat_of_zero_le h0
  have hx : x + 1 ≤ 2 ^ m := by
    have : (x : ℤ) < ((2 ^ m : ℕ) : ℤ) := by rwa [Int.natCast_pow]
    omega
  refine ⟨(x + 1) * n, ?_⟩
  have k : x ^ ((x + 1) * n) * 2 ^ n ≤ 2 ^ (m * ((x + 1) * n)) := by
    calc x ^ ((x + 1) * n) * 2 ^ n = (2 * x ^ (x + 1)) ^ n := by
          rw [Nat.mul_pow, Nat.pow_mul, Nat.mul_comm]
      _ ≤ ((x + 1) ^ (x + 1)) ^ n := Nat.pow_le_pow_left (two_mul_pow_le x) n
      _ ≤ ((2 ^ m) ^ (x + 1)) ^ n := Nat.pow_le_pow_left (Nat.pow_le_pow_left hx _) n
      _ = 2 ^ (m * ((x + 1) * n)) := by rw [← Nat.pow_mul, ← Nat.pow_mul]
  have l := Int.ofNat_le.mpr k
  rwa [Int.natCast_mul, Int.natCast_pow, Int.natCast_pow, Int.natCast_pow] at l

/-! ### The zero-one law -/

namespace LowerValuation

theorem lessThanFull_fair {U : CoinOpen} :
    LessThanFull fair U ↔ ∃ m q, q < 2 ^ m ∧ AtMost U.mem m q := by
  refine exists_congr fun m => exists_congr fun q => ?_
  rw [not_fair_lt, and_comm]
  exact and_congr_left' ⟨fun h => Int.not_le.mp fun le => fair_top_le m ((fair ⊤).down h le),
    fair_top_lt⟩

/-- If the bounds are the powers of a number below `1`, some open is small. -/
theorem exists_small_of_pow {I : ℕ → CoinOpen} {m : ℕ} {q : ℤ} (h0 : 0 ≤ q) (hq : q < 2 ^ m)
    (h : ∀ k, AtMost (I k).mem (m * k) (q ^ k)) (n : ℕ) : ∃ k, Small fair n (I k) := by
  obtain ⟨k, hk⟩ := pow_small h0 hq n
  refine ⟨k, not_fair_lt.mpr fun r c l => le_of_mul_two_pow_le (m := m * k) ?_⟩
  have e := mul_two_pow_le (h k r c l) n
  have f := mul_two_pow_le hk r
  calc c * 2 ^ n * 2 ^ (m * k) = c * 2 ^ (m * k) * 2 ^ n := by ring
    _ ≤ q ^ k * 2 ^ r * 2 ^ n := e
    _ = q ^ k * 2 ^ n * 2 ^ r := by ring
    _ ≤ 2 ^ (m * k) * 2 ^ r := f
    _ = 1 * 2 ^ r * 2 ^ (m * k) := by ring

/-- Repeated improvement of an open of less than full measure makes it small. -/
theorem exists_small_iterate {U : CoinOpen} (less : LessThanFull fair U) (n : ℕ) :
    ∃ k, Small fair n (iterate U k) := by
  obtain ⟨m, q, hq, hU⟩ := lessThanFull_fair.mp less
  exact exists_small_of_pow hU.nonneg hq (atMost_iterate hU) n

/-- **Kolmogorov's zero-one law, without choice.** A sublocale of the space of
coin sequences that is stable under flipping finitely many coins and has less
than full measure is null. -/
theorem tail_zero_one {Z : SigmaSublocale CoinOpen} (st : Stable flips Z)
    (less : Deficient fair Z) : Null fair Z := by
  obtain ⟨U, le, less⟩ := less
  intro n
  obtain ⟨k, hk⟩ := exists_small_iterate less n
  exact ⟨iterate U k, le_openSub_iff.mpr (rel_iterate st (le_openSub_iff.mp le) k), hk⟩

/-- Every open of less than full measure can be left by flipping coins, with
a strategy. -/
theorem exits_flips {U : CoinOpen} (less : LessThanFull fair U) : Exits fair flips U :=
  (zero_one_iff flips_acting).mpr (fun _ st h => tail_zero_one st h) U less

end LowerValuation
end Constructive
