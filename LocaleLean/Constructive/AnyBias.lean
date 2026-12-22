/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Constructive.Almost
import LocaleLean.Constructive.Biased

/-! # Zero-one laws for coins with any bias, without choice

Let `q : ℕ → Bool` be the binary digits of a number `p`. Write fair coins into a table with
infinitely many rows. To toss a coin with bias `p`, compare a row with `q`: the first place where
they differ decides whether the row is below `p`. The coin is heads if it is.

A row that agrees with `q` for ever decides nothing. So this map is defined only almost everywhere
(`biasMap`). If row `i` is read for `s + i + 1` steps only, then the map is defined everywhere,
and it is right outside an open of measure at most `1 / 2 ^ s` (`tie`, `small_ties`). Therefore
the zero-one laws pass from fair coins to these coins (`biased_wandering_zero_one`,
`biased_two_sided_zero_one`, `biased_exchangeable_zero_one`).

The coins are independent and have the bias `q` (`biasLaw_cylinder`). For the digits `0, 1, 0, 1,
…` the chance of heads is one third (`biasLaw_third`).
-/

open SigmaCompleteLattice SigmaSublocale

namespace Constructive
open CoinOpen LowerValuation

/-! ### A table of coins -/

/-- The sum of the numbers up to `s`. -/
def tri : ℕ → ℕ
  | 0 => 0
  | s + 1 => tri s + (s + 1)

/-- The place of the coin in row `i` and column `j`. -/
def cell (i j : ℕ) : ℕ := tri (i + j) + i

/-- The row and the column of a place. -/
def uncell : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | n + 1 => match uncell n with
    | (i, 0) => (0, i + 1)
    | (i, j + 1) => (i + 1, j)

theorem uncell_tri (s : ℕ) : ∀ i j, i + j = s → uncell (tri s + i) = (i, j) := by
  induction s with
  | zero =>
    intro i j h
    obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 0 := by constructor <;> omega
    rfl
  | succ s ih =>
    intro i
    induction i with
    | zero =>
      intro j h
      obtain rfl : j = s + 1 := by omega
      change uncell (tri s + s + 1) = _
      rw [uncell, ih s 0 rfl]
    | succ i ihi =>
      intro j h
      rw [← Nat.add_assoc, uncell, ihi (j + 1) (by omega)]

theorem uncell_cell (i j : ℕ) : uncell (cell i j) = (i, j) := uncell_tri _ i j rfl

theorem cell_uncell (n : ℕ) : cell (uncell n).1 (uncell n).2 = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [uncell]
    generalize uncell n = p at ih ⊢
    obtain ⟨i, j⟩ := p
    cases j with
    | zero =>
      change cell i 0 = n at ih
      change cell 0 (i + 1) = n + 1
      rw [← ih]
      change tri (0 + (i + 1)) + 0 = tri i + i + 1
      rw [Nat.zero_add, tri]
      omega
    | succ j =>
      change cell i (j + 1) = n at ih
      change cell (i + 1) j = n + 1
      rw [← ih, cell, cell, Nat.add_right_comm, Nat.add_assoc i]
      omega

theorem cell_inj {i j i' j' : ℕ} (h : cell i j = cell i' j') : i = i' ∧ j = j' := by
  have h := congrArg uncell h
  rw [uncell_cell, uncell_cell] at h
  exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩

theorem tri_mono {s t : ℕ} (h : s ≤ t) : tri s ≤ tri t := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (Nat.le_add_right _ _)

theorem cell_lt {i j T : ℕ} (h : j < T) : cell i j < cell i T := by
  have k := tri_mono (show i + j + 1 ≤ i + T by omega)
  rw [tri] at k
  unfold cell
  omega

theorem row_le (n : ℕ) : (uncell n).1 ≤ n := by
  conv_rhs => rw [← cell_uncell n]
  exact Nat.le_add_left _ _

/-- Move the rows of the table by a rule. -/
def rows (σ : ℕ → ℕ) (n : ℕ) : ℕ := cell (σ (uncell n).1) (uncell n).2

theorem rows_cell (σ : ℕ → ℕ) (i j : ℕ) : rows σ (cell i j) = cell (σ i) j := by
  rw [rows, uncell_cell]

theorem rows_injective {σ : ℕ → ℕ} (inj : ∀ i j, σ i = σ j → i = j) (m n : ℕ)
    (h : rows σ m = rows σ n) : m = n := by
  obtain ⟨h1, h2⟩ := cell_inj h
  rw [← cell_uncell m, ← cell_uncell n, inj _ _ h1, h2]

theorem rows_wanders {σ : ℕ → ℕ} {N : ℕ} (wander : ∀ i, i < N → N ≤ σ i) (n : ℕ) (hn : n < N) :
    N ≤ rows σ n :=
  Nat.le_trans (wander _ (Nat.lt_of_le_of_lt (row_le n) hn)) (Nat.le_add_left _ _)

/-! ### Comparing a row with the digits -/

section Digits
variable (q : ℕ → Bool)

/-- Compare the first `T` coins with the digits. At the first difference the digit tells which of
the two numbers is larger. -/
def scan : ℕ → (ℕ → Bool) → Option Bool
  | 0, _ => none
  | T + 1, b => match scan T b with
    | some c => some c
    | none => if b T = q T then none else some (q T)

variable {q}

theorem scan_congr {T : ℕ} {b b' : ℕ → Bool} (h : ∀ j, j < T → b j = b' j) :
    scan q T b = scan q T b' := by
  induction T with
  | zero => rfl
  | succ T ih =>
    rw [scan, scan, ih fun j hj => h j (Nat.lt_succ_of_lt hj), h T (Nat.lt_succ_self T)]

theorem scan_mono {S T : ℕ} (le : S ≤ T) {b : ℕ → Bool} {c : Bool} (h : scan q S b = some c) :
    scan q T b = some c := by
  induction le with
  | refl => exact h
  | step _ ih => rw [scan, ih]

/-- The coins in row `i`. -/
def row (v : List Bool) (i j : ℕ) : Bool := v.getD (cell i j) false

variable (q) in
/-- Coin `i` is known to be `c`. -/
def Known (v : List Bool) (i : ℕ) (c : Bool) : Prop :=
  ∃ T, Fits (cell i) T v.length ∧ scan q T (row v i) = some c

theorem fits_cell {i T L : ℕ} (h : cell i T ≤ L) : Fits (cell i) T L :=
  fun _ hj => Nat.lt_of_lt_of_le (cell_lt hj) h

theorem row_append {v : List Bool} {i T : ℕ} (h : Fits (cell i) T v.length) (u : List Bool) (j : ℕ)
    (hj : j < T) : row (v ++ u) i j = row v i j := getD_append_left (h j hj) u

theorem Known.append {v : List Bool} {i : ℕ} {c : Bool} (h : Known q v i c) (u : List Bool) :
    Known q (v ++ u) i c := by
  obtain ⟨T, hT, h⟩ := h
  exact ⟨T, hT.mono (Nat.le_refl _) (by rw [List.length_append]; exact Nat.le_add_right _ _),
    by rwa [scan_congr (row_append hT u)]⟩

theorem Known.unique {v : List Bool} {i : ℕ} {c d : Bool} (h : Known q v i c)
    (k : Known q v i d) : c = d := by
  obtain ⟨S, _, h⟩ := h
  obtain ⟨T, _, k⟩ := k
  have h := scan_mono (Nat.le_add_right S T) h
  rw [scan_mono (Nat.le_add_left T S) k] at h
  exact (Option.some.inj h).symm

/-! ### The map -/

theorem cover_and {A B : List Bool → Prop} (hA : Extends A) (hB : Extends B) {v : List Bool}
    (h : Cover A v) (k : Cover B v) : Cover (fun w => A w ∧ B w) v := by
  obtain ⟨m, hm⟩ := h.depth hA
  obtain ⟨n, hn⟩ := k.depth hB
  refine cover_of_depth (n := m + n) fun u hu => ⟨?_, ?_⟩
  · rw [← List.take_append_drop m u, ← List.append_assoc]
    exact hA _ _ (hm _ (List.length_take_of_le (by omega)))
  · rw [← List.take_append_drop n u, ← List.append_assoc]
    exact hB _ _ (hn _ (List.length_take_of_le (by omega)))

variable (q) in
/-- The coins at the places `σ 0, σ 1, …` are known to form a word in `U`. -/
def Reads (σ : ℕ → ℕ) (U : CoinOpen) (v : List Bool) : Prop :=
  ∃ w, U.mem w ∧ ∀ i, i < w.length → Known q v (σ i) (w.getD i false)

theorem reads_extends (σ : ℕ → ℕ) (U : CoinOpen) : Extends (Reads q σ U) :=
  fun _ u ⟨w, hw, h⟩ => ⟨w, hw, fun i hi => (h i hi).append u⟩

theorem known_extends (i : ℕ) : Extends fun v => ∃ c, Known q v i c :=
  fun _ u h => h.imp fun _ h => h.append u

variable (q) in
/-- The fair coins for which the biased coins are known to be in `U`. -/
def biasInv (U : CoinOpen) : CoinOpen := generate _ (reads_extends (q := q) (fun i => i) U)

variable (q) in
/-- The fair coins for which coin `i` is known. -/
def biasDom (i : ℕ) : CoinOpen := generate _ (known_extends (q := q) i)

theorem eq_of_letters {w w' : List Bool} (h : w.length ≤ w'.length)
    (e : ∀ i, i < w.length → w.getD i false = w'.getD i false) : w = w'.take w.length := by
  rw [take_eq_pick h]
  conv_lhs => rw [← pick_id w]
  exact pick_congr e

theorem biasInv_inf (U V : CoinOpen) : biasInv q U ⊓ biasInv q V ≤ biasInv q (U ⊓ V) := by
  intro v h
  refine (cover_and (reads_extends _ U) (reads_extends _ V) h.1 h.2).le
    (U := biasInv q (U ⊓ V)) fun x ⟨⟨w, hw, h⟩, ⟨w', hw', h'⟩⟩ => .base ?_
  rcases Nat.le_total w.length w'.length with le | le
  · refine ⟨w', ⟨?_, hw'⟩, h'⟩
    have e := eq_of_letters le fun i hi => (h i hi).unique (h' i (Nat.lt_of_lt_of_le hi le))
    rw [← List.take_append_drop w.length w', ← e]
    exact U.append _ hw
  · refine ⟨w, ⟨hw, ?_⟩, h⟩
    have e := eq_of_letters le fun i hi => (h' i hi).unique (h i (Nat.lt_of_lt_of_le hi le))
    rw [← List.take_append_drop w'.length w, ← e]
    exact V.append _ hw'

/-! ### Reading each row for a fixed time -/

variable (q) in
/-- Row `i` is read for `s + i + 1` steps. If nothing is decided by then, the coin is tails. -/
def cutCode (s : ℕ) : Code where
  letter i v := (scan q (s + i + 1) (row v i)).getD false
  bound i := cell i (s + i + 1)
  settled i v u h := by rw [scan_congr (row_append (fits_cell h) u)]

variable (q) in
/-- The first `T` digits. -/
def digits : ℕ → List Bool
  | 0 => []
  | T + 1 => digits T ++ [q T]

theorem length_digits (T : ℕ) : (digits q T).length = T := by
  induction T with
  | zero => rfl
  | succ T ih => rw [digits, List.length_append, ih]; rfl

theorem scan_none_iff {σ : ℕ → ℕ} {T : ℕ} {v : List Bool} :
    scan q T (fun j => v.getD (σ j) false) = none ↔ pick σ T v = digits q T := by
  induction T with
  | zero => exact ⟨fun _ => rfl, fun _ => rfl⟩
  | succ T ih =>
    rw [scan, pick_add, digits]
    constructor
    · intro h
      cases k : scan q T (fun j => v.getD (σ j) false) with
      | some c => rw [k] at h; exact absurd h (by simp only [reduceCtorEq, not_false_eq_true])
      | none =>
        rw [k] at h
        rw [ih.mp k]
        rcases Decidable.em (v.getD (σ T) false = q T) with e | e
        · exact congrArg (fun b => _ ++ [b]) e
        · rw [show (match (none : Option Bool) with
            | some c => some c
            | none => if v.getD (σ T) false = q T then none else some (q T)) = some (q T) from
            ite_eq_right e] at h
          exact absurd h (by simp only [reduceCtorEq, not_false_eq_true])
    · intro h
      obtain ⟨h1, h2⟩ := List.append_inj h ((length_pick _ _ _).trans (length_digits T).symm)
      rw [ih.mpr h1]
      exact ite_eq_left (List.cons.inj h2).1

variable (q) in
/-- Row `i` agrees with the first `T` digits. -/
def tie (i T : ℕ) : CoinOpen where
  mem v := ∀ u, cell i T ≤ (v ++ u).length → pick (cell i) T (v ++ u) = digits q T
  append w h u hu := by
    rw [List.append_assoc] at hu ⊢
    exact h _ hu
  glue {v} h u hu := by
    cases u with
    | nil =>
      rw [List.append_nil] at hu ⊢
      have k := h true [] (by
        rw [List.append_nil, List.length_append]; exact Nat.le_trans hu (Nat.le_add_right _ _))
      rwa [List.append_nil, pick_append (fits_cell hu)] at k
    | cons b u =>
      have k := h b u (by rwa [List.append_assoc])
      rwa [List.append_assoc] at k

theorem mem_tie {i T : ℕ} {v : List Bool} (h : cell i T ≤ v.length) :
    (tie q i T).mem v ↔ pick (cell i) T v = digits q T := by
  have fit : Fits (cell i) T v.length := fits_cell h
  refine ⟨fun k => ?_, fun k u _ => by rwa [pick_append fit]⟩
  have k := k [] (by rwa [List.append_nil])
  rwa [List.append_nil] at k

variable (q) in
/-- Some row is not decided in time. -/
def ties (s : ℕ) : CoinOpen := σSup fun i => tie q i (s + i + 1)

/-- In time, either there is a tie or the coin is known. -/
theorem tie_or_known (s i : ℕ) {v : List Bool} (h : (cutCode q s).bound i ≤ v.length) :
    (ties q s).mem v ∨ Known q v i ((cutCode q s).letter i v) := by
  cases k : scan q (s + i + 1) (row v i) with
  | none => exact .inl (.base ⟨i, (mem_tie h).mpr (scan_none_iff (σ := cell i).mp k)⟩)
  | some c =>
    refine .inr ⟨s + i + 1, fits_cell h, ?_⟩
    change _ = some ((scan q (s + i + 1) (row v i)).getD false)
    rw [k]
    rfl

theorem tie_or_all (s n : ℕ) {v : List Bool} (h : (cutCode q s).Enough n v.length) :
    (ties q s).mem v ∨ ∀ i, i < n → Known q v i ((cutCode q s).letter i v) := by
  induction n with
  | zero => exact .inr fun i hi => absurd hi (Nat.not_lt_zero i)
  | succ n ih =>
    rcases ih (h.mono (Nat.le_succ n) (Nat.le_refl _)) with k | k
    · exact .inl k
    · refine (tie_or_known s n (h n (Nat.lt_succ_self n))).imp id fun l i hi => ?_
      rcases Nat.lt_or_ge i n with lt | ge
      · exact k i lt
      · obtain rfl := Nat.le_antisymm (Nat.le_of_lt_succ hi) ge
        exact l

theorem getD_out (c : Code) (v : List Bool) {i n : ℕ} (h : i < n) :
    (c.out n v).getD i false = c.letter i v := by
  induction n with
  | zero => exact absurd h (Nat.not_lt_zero i)
  | succ n ih =>
    rw [Code.out]
    rcases Nat.lt_or_ge i n with lt | ge
    · rw [getD_append_left (by rwa [Code.length_out]), ih lt]
    · obtain rfl := Nat.le_antisymm (Nat.le_of_lt_succ h) ge
      have k := getD_append_right (c.out i v) [c.letter i v] 0
      rwa [Code.length_out] at k

theorem ties_agree (s : ℕ) (U : CoinOpen) :
    ties q s ⊔ biasInv q U = ties q s ⊔ (cutCode q s).hom U := by
  apply le_antisymm
  · refine sup_le le_sup_left fun v h => Cover.le (U := ties q s ⊔ (cutCode q s).hom U) ?_ h
    rintro x ⟨w, hw, h⟩
    refine cover_of_depth (n := (cutCode q s).need w.length) fun u hu => ?_
    have fit := Code.enough_later (c := cutCode q s) x (Nat.le_of_eq hu.symm)
    refine (tie_or_all s w.length fit).imp id fun k => Code.mem_inverse (m := w.length) fit ?_
    have e := eq_of_letters (w := w) (w' := (cutCode q s).out w.length (x ++ u))
      (Nat.le_of_eq (Code.length_out _ _).symm) fun i hi => by
        rw [getD_out _ _ hi]
        exact ((h i hi).append u).unique (k i hi)
    rw [List.take_of_length_le (Nat.le_of_eq (Code.length_out _ _))] at e
    rwa [← e]
  · refine sup_le le_sup_left ?_
    rintro v ⟨m, h⟩
    refine cover_of_depth (n := (cutCode q s).need m) fun u hu => ?_
    have fit := Code.enough_later (c := cutCode q s) v (Nat.le_of_eq hu.symm)
    refine (tie_or_all s m fit).imp id fun k => .base ⟨_, h u fit, fun i hi => ?_⟩
    rw [Code.length_out] at hi
    rw [getD_out _ _ hi]
    exact k i hi

/-! ### Ties are rare -/

theorem total_eq_word : ∀ a : List Bool, total a.length (fun w => ind (decide (w = a))) = 1
  | [] => rfl
  | b :: a => by
    have e (c : Bool) : total a.length (fun w => ind (decide (c :: w = b :: a))) =
        ind (decide (c = b)) := by
      rcases Decidable.em (c = b) with rfl | ne
      · rw [decide_eq_true rfl]
        refine Eq.trans (total_congr fun w _ => ?_) (total_eq_word a)
        exact congrArg ind (decide_eq_decide.mpr ⟨fun h => (List.cons.inj h).2, fun h => by rw [h]⟩)
      · rw [decide_eq_false ne]
        refine (total_congr (g := fun _ => 0) fun w _ => ?_).trans
          ((total_const _ 0).trans (Int.zero_mul _))
        rw [decide_eq_false fun h => ne (List.cons.inj h).1]
        rfl
    rw [List.length_cons, total, e, e]
    cases b <;> rfl

theorem total_tie {i T L : ℕ} (h : cell i T ≤ L) :
    total L (fun v => ind (decide (pick (cell i) T v = digits q T))) * 2 ^ T = 2 ^ L := by
  rw [total_pick T L (cell i) (fits_cell h)
    (fun _ _ _ _ e => (cell_inj e).2) fun w => ind (decide (w = digits q T))]
  have k := total_eq_word (digits q T)
  rw [length_digits] at k
  rw [k, Int.one_mul]

/-- How many of the first `n` rows are not decided in time. -/
def tieCount (q : ℕ → Bool) (s : ℕ) : ℕ → List Bool → ℤ
  | 0, _ => 0
  | n + 1, v => tieCount q s n v + ind (decide (pick (cell n) (s + n + 1) v = digits q (s + n + 1)))

theorem tieCount_nonneg (s n : ℕ) (v : List Bool) : 0 ≤ tieCount q s n v := by
  induction n with
  | zero => exact Int.le_refl _
  | succ n ih => exact Int.add_nonneg ih (ind_nonneg _)

theorem one_le_tieCount {s i n : ℕ} (hi : i < n) {v : List Bool}
    (h : pick (cell i) (s + i + 1) v = digits q (s + i + 1)) : 1 ≤ tieCount q s n v := by
  induction n with
  | zero => exact absurd hi (Nat.not_lt_zero i)
  | succ n ih =>
    rw [tieCount]
    have a := tieCount_nonneg (q := q) s n v
    have b := ind_nonneg (decide (pick (cell n) (s + n + 1) v = digits q (s + n + 1)))
    rcases Nat.lt_or_ge i n with lt | ge
    · have := ih lt
      omega
    · obtain rfl := Nat.le_antisymm (Nat.le_of_lt_succ hi) ge
      rw [decide_eq_true h] at b ⊢
      change 1 ≤ _ + 1
      omega

theorem total_tieCount {s n L : ℕ} (h : ∀ i, i < n → cell i (s + i + 1) ≤ L) :
    total L (tieCount q s n) * 2 ^ (s + n) ≤ (2 ^ n - 1) * 2 ^ L := by
  induction n with
  | zero =>
    refine Int.le_of_eq ?_
    rw [show total L (tieCount q s 0) = 0 from (total_const L 0).trans (Int.zero_mul _)]
    ring
  | succ n ih =>
    have e : total L (tieCount q s (n + 1)) = total L (tieCount q s n) +
        total L fun v => ind (decide (pick (cell n) (s + n + 1) v = digits q (s + n + 1))) :=
      total_add _ _ _
    have a := Int.mul_le_mul_of_nonneg_left (ih fun i hi => h i (Nat.lt_succ_of_lt hi))
      (by decide : (0 : ℤ) ≤ 2)
    have b := total_tie (q := q) (h n (Nat.lt_succ_self n))
    rw [e, ← Nat.add_assoc, Int.add_mul, b]
    refine Int.le_trans (Int.le_of_eq ?_) (Int.le_trans (Int.add_le_add_right a (2 ^ L))
      (Int.le_of_eq ?_)) <;> ring

/-- **Ties have measure at most `1 / 2 ^ s`.** -/
theorem small_ties (s : ℕ) : Small fair s (ties q s) := by
  refine not_fair_lt.mpr fun r c h => ?_
  have ext (n : ℕ) : Extends fun v => ∃ i, i < n ∧ (tie q i (s + i + 1)).mem v :=
    fun _ u h => h.imp fun i h => ⟨h.1, (tie q i _).append u h.2⟩
  obtain ⟨d, hd⟩ := Many.of_cover (A := fun v => ∃ i, (tie q i (s + i + 1)).mem v)
    (fun _ u h => h.imp fun i => (tie q i _).append u) h
  obtain ⟨n, hn⟩ := Many.of_exists (f := fun n v => ∃ i, i < n ∧ (tie q i (s + i + 1)).mem v)
    (fun i j le v h => h.imp fun _ h => ⟨Nat.lt_of_lt_of_le h.1 le, h.2⟩)
    (hd.mono fun v ⟨i, h⟩ => ⟨i + 1, i, Nat.lt_succ_self i, h⟩)
  obtain ⟨L, hL⟩ := exists_le_all (fun i => cell i (s + i + 1)) n
  have hL' (i : ℕ) (hi : i < n) : cell i (s + i + 1) ≤ r + d + L :=
    Nat.le_trans (hL i hi) (Nat.le_add_left _ _)
  have k := (hn.refine (ext n) L).le_total (f := tieCount q s n) (fun v _ => tieCount_nonneg s n v)
    fun v hv ⟨i, hi, h⟩ => one_le_tieCount hi ((mem_tie (by rw [hv]; exact hL' i hi)).mp h)
  have k := Int.le_trans (mul_two_pow_le k (s + n)) (total_tieCount hL')
  have k := Int.le_trans k (Int.mul_le_mul_of_nonneg_right
    (Int.sub_le_self (2 ^ n) (by decide)) (Int.le_of_lt (two_pow_pos _)))
  refine le_of_mul_two_pow_le (m := d + L + n) ?_
  refine Int.le_trans (Int.le_of_eq ?_) (Int.le_trans k (Int.le_of_eq ?_)) <;> ring

variable (q) in
/-- **The map from fair coins to coins with bias `q`**, defined almost everywhere. -/
def biasMap : AlmostMap fair CoinOpen where
  inv := biasInv q
  dom := biasDom q
  inv_top := top_le_iff.mp fun _ _ =>
    .base ⟨[], trivial, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  inv_bot := le_bot_iff.mp fun _ h => Cover.le (U := ⊥) (fun _ ⟨_, h, _⟩ => h) h
  mono le _ h := Cover.le (U := biasInv q _) (fun _ ⟨w, hw, h⟩ => .base ⟨w, le w hw, h⟩) h
  inv_inf := biasInv_inf
  approx s := by
    refine ⟨ties q s, (cutCode q s).hom, (cutCode q s).image, small_ties s,
      (cutCode q s).isProper, fun i => top_le_iff.mp fun v _ => ?_, ties_agree s⟩
    refine cover_of_depth (n := (cutCode q s).bound i) fun u hu => ?_
    refine (tie_or_known s i ?_).imp id fun h => .base ⟨_, h⟩
    rw [List.length_append, hu]
    exact Nat.le_add_left _ _

variable (q) in
/-- The law of independent coins with bias `q`. -/
def biasLaw : LowerValuation CoinOpen := (biasMap q).law

/-! ### Moving the rows moves the coins -/

theorem row_pick {σ : ℕ → ℕ} {M i T : ℕ} (h : Fits (cell i) T M) (v : List Bool) (j : ℕ)
    (hj : j < T) : row (pick (rows σ) M v) i j = row v (σ i) j := by
  rw [row, getD_pick (h j hj), rows_cell]
  rfl

theorem known_of_pick {σ : ℕ → ℕ} {M : ℕ} {v : List Bool} (fit : Fits (rows σ) M v.length)
    {i : ℕ} {c : Bool} (h : Known q (pick (rows σ) M v) i c) : Known q v (σ i) c := by
  obtain ⟨T, hT, h⟩ := h
  rw [length_pick] at hT
  rw [scan_congr (row_pick hT v)] at h
  refine ⟨T, fun j hj => ?_, h⟩
  rw [← rows_cell]
  exact fit _ (hT j hj)

/-- If coin `σ i` is known then so is coin `i` after the rows are moved. -/
theorem exists_known_pick {σ : ℕ → ℕ} {v : List Bool} {i : ℕ} {c : Bool} (h : Known q v (σ i) c) :
    ∃ M₀, ∀ M, M₀ ≤ M → ∀ u, Known q (pick (rows σ) M (v ++ u)) i c := by
  obtain ⟨T, hT, h⟩ := h
  refine ⟨cell i T, fun M hM u => ⟨T, by rw [length_pick]; exact fits_cell hM, ?_⟩⟩
  rwa [scan_congr (row_pick (fits_cell hM) _), scan_congr (row_append hT u)]

theorem all_extends (n : ℕ) : Extends fun v => ∀ i, i < n → ∃ c, Known q v i c :=
  fun _ u h i hi => known_extends i _ u (h i hi)

variable (q) in
/-- The first `n` coins are known. -/
def biasAll (n : ℕ) : CoinOpen := generate _ (all_extends (q := q) n)

theorem domain_biasAll (n : ℕ) : (biasMap q).domain.rel ⊤ (biasAll q n) := by
  have le_iff {A : CoinOpen} : (biasMap q).domain.rel ⊤ A ↔ (biasMap q).domain ≤ openSub A :=
    le_openSub_iff.symm
  induction n with
  | zero =>
    rw [show biasAll q 0 = ⊤ from top_le_iff.mp fun _ _ =>
      .base fun i hi => absurd hi (Nat.not_lt_zero i)]
    exact SigmaSublocale.refl _ _
  | succ n ih =>
    have k : (biasMap q).domain.rel (⊤ ⊓ ⊤) (biasDom q n ⊓ biasAll q n) :=
      SigmaSublocale.inf_congr _ (.dom n) ih
    rw [inf_top_eq] at k
    refine le_iff.mpr ((le_iff.mp k).trans (openSub_mono fun v h => ?_))
    refine (cover_and (known_extends n) (all_extends _)
      h.1 h.2).le (U := biasAll q (n + 1)) fun x hx => .base fun i hi => ?_
    rcases Nat.lt_or_ge i n with lt | ge
    · exact hx.2 i lt
    · obtain rfl := Nat.le_antisymm (Nat.le_of_lt_succ hi) ge
      exact hx.1

/-- If the first coins are known then they form a word. -/
theorem exists_word {v : List Bool} : ∀ n, (∀ i, i < n → ∃ c, Known q v i c) →
    ∃ z : List Bool, z.length = n ∧ ∀ i, i < n → Known q v i (z.getD i false)
  | 0, _ => ⟨[], rfl, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
  | n + 1, h => by
    obtain ⟨z, rfl, hz⟩ := exists_word n fun i hi => h i (Nat.lt_succ_of_lt hi)
    obtain ⟨c, hc⟩ := h z.length (Nat.lt_succ_self _)
    refine ⟨z ++ [c], List.length_append, fun i hi => ?_⟩
    rcases Nat.lt_or_ge i z.length with lt | ge
    · rw [getD_append_left lt]
      exact hz i lt
    · obtain rfl := Nat.le_antisymm (Nat.le_of_lt_succ hi) ge
      rwa [show (z ++ [c]).getD z.length false = c from getD_append_right z [c] 0]

/-- To compare opens on the domain it is enough to compare countably many parts, each where finitely
many coins are known. -/
theorem domain_sup {A B : CoinOpen} (P : ℕ → CoinOpen) (cover : A ≤ σSup P)
    (h : ∀ n, ∃ N, P n ⊓ biasAll q N ≤ B) : (biasMap q).domain.rel (A ⊔ B) B := by
  let D := (biasMap q).domain
  have part (n : ℕ) : D.rel (P n ⊔ B) B := by
    obtain ⟨N, h⟩ := h n
    have k : D.rel (P n ⊓ ⊤ ⊔ B) (P n ⊓ biasAll q N ⊔ B) :=
      D.sup_congr (D.inf_congr (D.refl _) (domain_biasAll N)) (D.refl _)
    rwa [inf_top_eq, sup_eq_right.mpr h] at k
  have k := D.σSup_congr part
  have e : (σSup fun _ : ℕ => B) = B := le_antisymm (σSup_le _ _ fun _ => le_rfl)
    (le_σSup (fun _ : ℕ => B) 0)
  rw [e] at k
  have l := D.inf_congr (D.refl (A ⊔ B)) k
  have le : A ⊔ B ≤ σSup fun n => P n ⊔ B := sup_le
    (cover.trans (σSup_le _ _ fun n => le_sup_left.trans (le_σSup (fun n => P n ⊔ B) n)))
    (le_sup_right.trans (le_σSup (fun n => P n ⊔ B) 0))
  rwa [inf_eq_left.mpr le, inf_eq_right.mpr le_sup_right] at l

variable (q) in
/-- The coins at the places `σ 0, σ 1, …` are known to form a word in `U`. -/
def biasAt (σ : ℕ → ℕ) (U : CoinOpen) : CoinOpen := generate _ (reads_extends (q := q) σ U)

theorem reindex_biasInv (σ : ℕ → ℕ) (U : CoinOpen) :
    reindex (rows σ) (biasInv q U) = biasAt q σ U := by
  apply le_antisymm
  · intro v h
    obtain ⟨M, h⟩ := mem_reindex.mp h
    obtain ⟨S, hS⟩ := exists_fits (rows σ) M
    refine Code.mem_of_later S fun u hu => ?_
    have fit : Fits (rows σ) M (v ++ u).length := hS.mono (Nat.le_refl _) (by
      rw [List.length_append, hu]; exact Nat.le_add_left _ _)
    obtain ⟨m, hm⟩ := Cover.depth (reads_extends _ _) (h u fit)
    obtain ⟨S', hS'⟩ := exists_fits (rows σ) (M + m)
    refine Code.mem_of_later S' fun u' hu' => ?_
    have fit' : Fits (rows σ) (M + m) (v ++ u ++ u').length := hS'.mono (Nat.le_refl _) (by
      rw [List.length_append, hu']; exact Nat.le_add_left _ _)
    have k := hm (pick (fun i => rows σ (M + i)) m (v ++ u ++ u')) (length_pick _ _ _)
    rw [← pick_append fit u', ← pick_add] at k
    obtain ⟨w, hw, k⟩ := k
    exact .base ⟨w, hw, fun i hi => known_of_pick fit' (k i hi)⟩
  · refine fun v h => Cover.le (U := reindex (rows σ) (biasInv q U)) (fun x ⟨w, hw, h⟩ => ?_) h
    obtain ⟨M, hM⟩ := late_below
      (P := fun i M => ∀ u, Known q (pick (rows σ) M (x ++ u)) i (w.getD i false))
      w.length fun i hi => exists_known_pick (h i hi)
    exact mem_reindex.mpr ⟨M, fun u _ => .base ⟨w, hw, fun i hi => hM M (Nat.le_refl M) i hi u⟩⟩

theorem moves_agree (σ : ℕ → ℕ) (U : CoinOpen) : (biasMap q).domain.rel
    (reindex (rows σ) (biasInv q U)) (biasInv q (reindex σ U)) := by
  let D := (biasMap q).domain
  rw [reindex_biasInv]
  -- the parts where the word is short, and where few coins are needed
  let P (n : ℕ) : CoinOpen := generate (fun v => ∃ w, w.length ≤ n ∧ U.mem w ∧
    ∀ i, i < w.length → Known q v (σ i) (w.getD i false)) fun _ u ⟨w, l, hw, h⟩ =>
      ⟨w, l, hw, fun i hi => (h i hi).append u⟩
  let Q (m : ℕ) : CoinOpen := generate (fun v => ∃ w : List Bool,
    (∀ u, Fits σ m (w ++ u).length → U.mem (pick σ m (w ++ u))) ∧
    ∀ i, i < w.length → Known q v i (w.getD i false)) fun _ u ⟨w, hw, h⟩ =>
      ⟨w, hw, fun i hi => (h i hi).append u⟩
  have one : D.rel (biasAt q σ U ⊔ biasInv q (reindex σ U)) (biasInv q (reindex σ U)) := by
    refine domain_sup P (fun v h => Cover.le (U := σSup P)
      (fun x ⟨w, hw, h⟩ => .base ⟨w.length, .base ⟨w, Nat.le_refl _, hw, h⟩⟩) h) fun n => ?_
    obtain ⟨N, hN⟩ := exists_fits σ n
    refine ⟨N, fun v h => ?_⟩
    refine (cover_and (fun _ u ⟨w, l, hw, h⟩ => ⟨w, l, hw, fun i hi => (h i hi).append u⟩)
      (all_extends _) h.1 h.2).le
      (U := biasInv q (reindex σ U)) fun x ⟨⟨w, l, hw, h⟩, all⟩ => ?_
    obtain ⟨z, hz, k⟩ := exists_word N all
    have fit : Fits σ w.length z.length := hN.mono l (Nat.le_of_eq hz.symm)
    refine .base ⟨z, mem_reindex_of_pick fit ?_, fun i hi => k i (Nat.lt_of_lt_of_eq hi hz)⟩
    have e := eq_of_letters (w := w) (w' := pick σ w.length z)
      (Nat.le_of_eq (length_pick _ _ _).symm) fun i hi => by
        rw [getD_pick hi]
        exact (h i hi).unique (k _ (Nat.lt_of_lt_of_eq (fit i hi) hz))
    rw [List.take_of_length_le (Nat.le_of_eq (length_pick _ _ _))] at e
    rwa [← e]
  have two : D.rel (biasInv q (reindex σ U) ⊔ biasAt q σ U) (biasAt q σ U) := by
    refine domain_sup Q (fun v h => Cover.le (U := σSup Q) (fun x ⟨w, hw, h⟩ =>
      (mem_reindex.mp hw).elim fun m hw => .base ⟨m, .base ⟨w, hw, h⟩⟩) h) fun m => ?_
    · obtain ⟨N, hN⟩ := exists_fits σ m
      refine ⟨N, fun v h => ?_⟩
      refine (cover_and (fun _ u ⟨w, hw, h⟩ => ⟨w, hw, fun i hi => (h i hi).append u⟩)
        (all_extends _) h.1 h.2).le
        (U := biasAt q σ U) fun x ⟨⟨w, hw, h⟩, all⟩ => ?_
      obtain ⟨z, hz, k⟩ := exists_word N all
      -- the word `w`, continued by the known coins
      let y := w ++ z.drop w.length
      have len : N ≤ y.length := by
        rw [List.length_append, List.length_drop, hz]; omega
      have known (i : ℕ) (hi : i < N) : Known q x i (y.getD i false) := by
        rcases Nat.lt_or_ge i w.length with lt | ge
        · rw [getD_append_left lt]
          exact h i lt
        · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le ge
          rw [getD_append_right]
          have l := k _ hi
          rw [← List.take_append_drop w.length z] at l
          have t : (z.take w.length).length = w.length := List.length_take_of_le (by omega)
          have g := getD_append_right (z.take w.length) (z.drop w.length) j
          rw [t] at g
          rwa [g] at l
      have fit : Fits σ m y.length := hN.mono (Nat.le_refl _) len
      refine .base ⟨_, hw _ fit, fun i hi => ?_⟩
      rw [length_pick] at hi
      rw [getD_pick hi]
      exact known _ (hN i hi)
  rw [sup_comm] at two
  exact D.trans (D.symm two) one

theorem moves_dom (σ : ℕ → ℕ) (j : ℕ) :
    (biasMap q).domain.rel ⊤ (reindex (rows σ) (biasDom q j)) := by
  have k : (biasMap q).domain ≤ openSub (biasDom q (σ j)) := le_openSub_iff.mpr (.dom (σ j))
  refine le_openSub_iff.mp (k.trans (openSub_mono fun v h => ?_))
  refine Cover.le (U := reindex (rows σ) (biasDom q j)) (fun x ⟨c, h⟩ => ?_) h
  obtain ⟨M, hM⟩ := exists_known_pick h
  exact mem_reindex.mpr ⟨M, fun u _ => .base ⟨c, hM M (Nat.le_refl M) u⟩⟩

/-! ### The laws -/

section Laws
variable {Z : SigmaSublocale CoinOpen}

/-- **The zero-one law for rules that move coins far away, for coins with any bias.** -/
theorem biased_wandering_zero_one {far : ℕ → ℕ → ℕ} (inj : ∀ N i j, far N i = far N j → i = j)
    (wander : ∀ N i, i < N → N ≤ far N i) (st : ∀ N, Z ≤ pullback (reindex (far N)) Z)
    (less : Deficient (biasLaw q) Z) : Null (biasLaw q) Z :=
  AlmostMap.zero_one (a := fun N => reindex (rows (far N))) (b := fun N => reindex (far N))
    (fun _ => moves_dom _) (fun _ => moves_agree _)
    (fun _ st less => wandering_zero_one (far := fun N => rows (far N))
      (fun N => rows_injective (inj N)) (fun N => rows_wanders (wander N)) st less) st less

theorem biased_power_zero_one {σ : ℕ → ℕ} (inj : ∀ i j, σ i = σ j → i = j) {time : ℕ → ℕ}
    (wander : ∀ N i, i < N → N ≤ power σ (time N) i) (st : Z ≤ pullback (reindex σ) Z)
    (less : Deficient (biasLaw q) Z) : Null (biasLaw q) Z :=
  biased_wandering_zero_one (far := fun N => power σ (time N)) (fun _ => power_injective inj _)
    wander (fun _ => le_pullback_power st _) less

/-- **The zero-one law for the one-sided shift, for coins with any bias.** -/
theorem biased_shift_zero_one {j : ℕ} (hj : 0 < j) (st : Z ≤ pullback (reindex (· + j)) Z)
    (less : Deficient (biasLaw q) Z) : Null (biasLaw q) Z :=
  biased_power_zero_one (fun _ _ h => Nat.add_right_cancel h) (time := fun N => N)
    (shift_wanders hj) st less

/-- **The zero-one law for the two-sided shift, for coins with any bias.** -/
theorem biased_two_sided_zero_one {z : ℤ} (nz : z ≠ 0) (st : Z ≤ pullback (reindex (slide z)) Z)
    (less : Deficient (biasLaw q) Z) : Null (biasLaw q) Z :=
  biased_power_zero_one (slide_injective z) (time := fun N => N) (slide_wanders nz) st less

/-- **The law of Hewitt and Savage for coins with any bias.** -/
theorem biased_exchangeable_zero_one (st : Stable swaps Z) (less : Deficient (biasLaw q) Z) :
    Null (biasLaw q) Z :=
  biased_wandering_zero_one farCycle_injective farCycle_wanders (le_pullback_farCycle st) less

end Laws

/-! ### The law of the coins -/

variable (q) in
/-- `tally q T true` and `tally q T false` count the words of length `T` that are below and above
the first `T` digits. So `tally q T true` is the number with these digits. `tally q T true / 2 ^
T` tends to the bias, and `tally q T false / 2 ^ T` to one minus the bias. -/
def tally : ℕ → Bool → ℤ
  | 0, _ => 0
  | T + 1, b => 2 * tally T b + ind (decide (q T = b))

theorem tally_add (T : ℕ) : tally q T true + tally q T false + 1 = 2 ^ T := by
  induction T with
  | zero => rfl
  | succ T ih =>
    have e : ind (decide (q T = true)) + ind (decide (q T = false)) = 1 := by cases q T <;> rfl
    have e2 : (2 : ℤ) ^ (T + 1) = 2 * 2 ^ T := by ring
    rw [tally, tally, e2]
    omega

variable (q) in
/-- The decision of the first `T` letters of a word. -/
def verdict (T : ℕ) (v : List Bool) : Option Bool := scan q T fun j => v.getD j false

theorem total_none (T : ℕ) : total T (fun v => ind (decide (verdict q T v = none))) = 1 := by
  have k := total_eq_word (digits q T)
  rw [length_digits] at k
  refine Eq.trans (total_congr fun v hv => congrArg ind (decide_eq_decide.mpr ?_)) k
  have e : pick (fun i => i) T v = v := by rw [← hv]; exact pick_id v
  exact (scan_none_iff (σ := fun i => i)).trans (by rw [e])

theorem verdict_snoc {T : ℕ} {v : List Bool} (hv : v.length = T) (c : Bool) :
    verdict q (T + 1) (v ++ [c]) = match verdict q T v with
      | some d => some d
      | none => if c = q T then none else some (q T) := by
  rw [verdict, scan, verdict, scan_congr (b' := fun j => v.getD j false) fun j hj =>
    getD_append_left (by rwa [hv]) _]
  have e : (v ++ [c]).getD T false = c := by
    have k := getD_append_right v [c] 0
    rwa [hv] at k
  rw [e]

theorem ind_verdict {T : ℕ} {v : List Bool} (hv : v.length = T) (b : Bool) :
    ind (decide (verdict q (T + 1) (v ++ [false]) = some b)) +
      ind (decide (verdict q (T + 1) (v ++ [true]) = some b)) =
    2 * ind (decide (verdict q T v = some b)) +
      ind (decide (q T = b)) * ind (decide (verdict q T v = none)) := by
  rw [verdict_snoc hv, verdict_snoc hv]
  generalize verdict q T v = o
  generalize q T = d
  cases o with
  | some c => cases b <;> cases c <;> cases d <;> rfl
  | none => cases b <;> cases d <;> rfl

/-- `tally` counts the words that decide the coin. -/
theorem total_verdict (b : Bool) (T : ℕ) :
    total T (fun v => ind (decide (verdict q T v = some b))) = tally q T b := by
  induction T with
  | zero => rfl
  | succ T ih =>
    rw [total_append]
    refine (total_congr fun v hv => ind_verdict hv b).trans ?_
    rw [total_add, total_mul, total_mul, total_none, ih, Int.mul_one, tally]

variable (q) in
/-- The number of tables with `T` columns whose rows are decided to be the letters of `w`. -/
def tallies (T : ℕ) : List Bool → ℤ
  | [] => 1
  | b :: w => tally q T b * tallies T w

variable (q) in
/-- The rows of a table, written one after another, are decided to be the letters of `w`. -/
def decides (T : ℕ) : List Bool → List Bool → Bool
  | [], _ => true
  | b :: w, x => decide (verdict q T (x.take T) = some b) && decides T w (x.drop T)

theorem total_decides (T : ℕ) : ∀ w : List Bool,
    total (T * w.length) (fun x => ind (decides q T w x)) = tallies q T w
  | [] => rfl
  | b :: w => by
    rw [List.length_cons, Nat.mul_succ, Nat.add_comm, total_append, tallies, ← total_verdict b T,
      Int.mul_comm, ← total_mul]
    refine total_congr fun x hx => ?_
    rw [Int.mul_comm, ← total_decides T w, ← total_mul]
    refine total_congr fun y _ => ?_
    rw [decides, List.take_left' hx, List.drop_left' hx]
    cases decide (verdict q T x = some b) <;> cases decides q T w y <;> rfl

/-- The places of a table with `T` columns that starts at row `i`, row by row. -/
def table (T i k : ℕ) : ℕ := cell (i + k / T) (k % T)

theorem table_distinct (T i n : ℕ) : Distinct (table T i) n := fun a b _ _ h => by
  obtain ⟨h1, h2⟩ := cell_inj h
  rw [← Nat.div_add_mod a T, ← Nat.div_add_mod b T, Nat.add_left_cancel h1, h2]

theorem decides_iff {T : ℕ} (v : List Bool) : ∀ (w : List Bool) (i : ℕ),
    decides q T w (pick (table T i) (T * w.length) v) = true ↔
      ∀ j, j < w.length → scan q T (row v (i + j)) = some (w.getD j false)
  | [], i => ⟨fun _ j hj => absurd hj (Nat.not_lt_zero j), fun _ => rfl⟩
  | b :: w, i => by
    have first : pick (table T i) T v = pick (cell i) T v := pick_congr fun j hj => by
      rw [table, Nat.div_eq_of_lt hj, Nat.mod_eq_of_lt hj]
      rfl
    have rest : pick (fun k => table T i (T + k)) (T * w.length) v =
        pick (table T (i + 1)) (T * w.length) v := pick_congr fun j hj => by
      have pos : 0 < T := Nat.pos_of_ne_zero fun e => by
        rw [e, Nat.zero_mul] at hj
        exact absurd hj (Nat.not_lt_zero j)
      rw [table, table, Nat.add_comm T j, Nat.add_div_right j pos, Nat.add_mod_right,
        Nat.add_comm (j / T) 1, Nat.add_assoc]
    rw [List.length_cons, Nat.mul_succ, Nat.add_comm (T * w.length), pick_add, first, rest, decides,
      List.take_left' (length_pick _ _ _), List.drop_left' (length_pick _ _ _), Bool.and_eq_true,
      decides_iff v w (i + 1), decide_eq_true_iff, verdict,
      scan_congr (b' := row v i) fun j hj => getD_pick hj]
    constructor
    · rintro ⟨h, k⟩ j hj
      cases j with
      | zero => exact h
      | succ j =>
        have l := k j (Nat.lt_of_succ_lt_succ hj)
        rwa [Nat.add_assoc, Nat.add_comm 1 j] at l
    · intro h
      refine ⟨h 0 (Nat.succ_pos _), fun j hj => ?_⟩
      rw [Nat.add_assoc, Nat.add_comm 1 j]
      exact h (j + 1) (Nat.succ_lt_succ hj)

variable (q) in
/-- With `T` columns the first coins are known to be the letters of `w`. -/
def Settles (w : List Bool) (T : ℕ) (v : List Bool) : Prop := ∀ i, i < w.length →
  Fits (cell i) T v.length ∧ scan q T (row v i) = some (w.getD i false)

theorem settles_extends (w : List Bool) (T : ℕ) : Extends (Settles q w T) := fun v u h i hi =>
  ⟨(h i hi).1.mono (Nat.le_refl _) (by rw [List.length_append]; exact Nat.le_add_right _ _),
    by rw [scan_congr (row_append (h i hi).1 u)]; exact (h i hi).2⟩

variable (q) in
/-- The part of the inverse image of a cylinder that is found with `T` columns. -/
def stage (w : List Bool) (T : ℕ) : CoinOpen := generate _ (settles_extends (q := q) w T)

theorem exists_length (n T : ℕ) : ∃ L, ∀ i, i < n → Fits (cell i) T L := by
  obtain ⟨L, h⟩ := exists_le_all (fun i => cell i T) n
  exact ⟨L, fun i hi => fits_cell (h i hi)⟩

theorem mem_stage {w : List Bool} {T : ℕ} {v : List Bool} (h : ∀ i, i < w.length →
    ∃ S, S ≤ T ∧ Fits (cell i) S v.length ∧ scan q S (row v i) = some (w.getD i false)) :
    (stage q w T).mem v := by
  obtain ⟨L, hL⟩ := exists_length w.length T
  refine cover_of_depth (n := L) fun u hu i hi => ?_
  obtain ⟨S, le, fit, k⟩ := h i hi
  refine ⟨(hL i hi).mono (Nat.le_refl _) (by
    rw [List.length_append, hu]; exact Nat.le_add_left _ _), scan_mono le ?_⟩
  rwa [scan_congr (row_append fit u)]

theorem stage_mono (w : List Bool) (T : ℕ) : stage q w T ≤ stage q w (T + 1) := fun _ h =>
  Cover.le (U := stage q w (T + 1)) (fun _ h => mem_stage fun i hi =>
    ⟨T, Nat.le_succ T, (h i hi).1, (h i hi).2⟩) h

theorem biasInv_cylinder (w : List Bool) : biasInv q (cylinder w) = σSup (stage q w) := by
  apply le_antisymm
  · refine fun v h => Cover.le (U := σSup (stage q w)) ?_ h
    rintro x ⟨_, ⟨_, ⟨z, rfl⟩, _⟩, h⟩
    have each (i : ℕ) (hi : i < w.length) : ∃ T₀, ∀ T, T₀ ≤ T → ∃ S, S ≤ T ∧
        Fits (cell i) S x.length ∧ scan q S (row x i) = some (w.getD i false) := by
      obtain ⟨S, fit, k⟩ := h i (by rw [List.length_append]; omega)
      rw [getD_append_left hi] at k
      exact ⟨S, fun T le => ⟨S, le, fit, k⟩⟩
    obtain ⟨T, hT⟩ := late_below w.length each
    exact .base ⟨T, mem_stage (hT T (Nat.le_refl T))⟩
  · refine σSup_le _ _ fun T v h => Cover.le (U := biasInv q (cylinder w)) (fun x h => ?_) h
    exact .base ⟨w, ⟨trivial, List.prefix_refl w, trivial⟩, fun i hi => ⟨T, h i hi⟩⟩

theorem fair_stage (w : List Bool) (T : ℕ) {n : ℕ} {k : ℤ} : (fair (stage q w T)).lt n k ↔
    k * 2 ^ (T * w.length) < tallies q T w * 2 ^ n := by
  obtain ⟨L₁, h₁⟩ := exists_length w.length T
  obtain ⟨L₂, h₂⟩ := exists_fits (table T 0) (T * w.length)
  have fit (i : ℕ) (hi : i < w.length) : Fits (cell i) T (L₁ + L₂) :=
    (h₁ i hi).mono (Nat.le_refl _) (Nat.le_add_right _ _)
  have fit' : Fits (table T 0) (T * w.length) (L₁ + L₂) :=
    h₂.mono (Nat.le_refl _) (Nat.le_add_left _ _)
  have count := total_pick _ _ _ fit' (table_distinct T 0 _) fun x => ind (decides q T w x)
  rw [total_decides] at count
  refine (fair_lt_of_decided (T := L₁ + L₂)
    (f := fun v => decides q T w (pick (table T 0) (T * w.length) v)) fun v hv => ?_).trans ?_
  · have e : pick (table T 0) (T * w.length) (v.take (L₁ + L₂)) =
        pick (table T 0) (T * w.length) v := by
      conv_rhs => rw [← List.take_append_drop (L₁ + L₂) v]
      exact (pick_append (by rwa [List.length_take_of_le hv]) _).symm
    rw [e, decides_iff]
    have fit (i : ℕ) (hi : i < w.length) := (fit i hi).mono (Nat.le_refl _) hv
    constructor
    · intro h i hi
      obtain ⟨m, hm⟩ := Cover.depth (settles_extends w T) h
      have k := (hm (List.replicate m true) List.length_replicate i hi).2
      rw [Nat.zero_add]
      rwa [scan_congr (row_append (fit i hi) _)] at k
    · intro h
      exact .base fun i hi => ⟨fit i hi, by have k := h i hi; rwa [Nat.zero_add] at k⟩
  · have a := two_pow_pos (T * w.length)
    have b := two_pow_pos (L₁ + L₂)
    have e : total (L₁ + L₂) (fun v => ind (decides q T w (pick (table T 0) (T * w.length) v))) *
        2 ^ n * 2 ^ (T * w.length) = tallies q T w * 2 ^ n * 2 ^ (L₁ + L₂) := by
      rw [Int.mul_right_comm, count, Int.mul_right_comm]
    constructor
    · intro h
      have h := Int.mul_lt_mul_of_pos_right h a
      rw [e, Int.mul_right_comm] at h
      exact Int.lt_of_mul_lt_mul_right h (Int.le_of_lt b)
    · intro h
      have h := Int.mul_lt_mul_of_pos_right h b
      rw [← e, Int.mul_right_comm] at h
      exact Int.lt_of_mul_lt_mul_right h (Int.le_of_lt a)

/-- **The coins are independent and have bias `q`.** The chance that they start with `w` is the
increasing limit of the products of `tally q T b / 2 ^ T` over the letters `b` of `w`. -/
theorem biasLaw_cylinder (w : List Bool) {n : ℕ} {k : ℤ} : (biasLaw q (cylinder w)).lt n k ↔
    ∃ T, k * 2 ^ (T * w.length) < tallies q T w * 2 ^ n := by
  change (fair (biasInv q (cylinder w))).lt n k ↔ _
  rw [biasInv_cylinder]
  constructor
  · intro h
    obtain ⟨T, h⟩ := fair.cont' _ (stage_mono w) _ _ h
    exact ⟨T, (fair_stage w T).mp h⟩
  · rintro ⟨T, h⟩
    exact fair.mono (le_σSup (stage q w) T) _ _ ((fair_stage w T).mpr h)

end Digits

/-! ### A coin with bias one third -/

/-- The binary digits `0, 1, 0, 1, …` of one third. -/
def third : ℕ → Bool
  | 0 => false
  | n + 1 => !third n

theorem tally_third (T : ℕ) : 3 * tally third T true + cond (third T) 2 1 = 2 ^ T := by
  induction T with
  | zero => rfl
  | succ T ih =>
    have e : (2 : ℤ) ^ (T + 1) = 2 * 2 ^ T := by ring
    rw [tally, third, e, ← ih]
    generalize tally third T true = t
    cases third T
    · change 3 * (2 * t + 0) + 2 = 2 * (3 * t + 1)
      omega
    · change 3 * (2 * t + 1) + 1 = 2 * (3 * t + 2)
      omega

/-- **The chance of heads is one third.** -/
theorem biasLaw_third {n : ℕ} {k : ℤ} :
    (biasLaw third (cylinder [true])).lt n k ↔ 3 * k < 2 ^ n := by
  refine (biasLaw_cylinder [true]).trans ?_
  have e (T : ℕ) : T * [true].length = T := Nat.mul_one T
  have e' (T : ℕ) : tallies third T [true] = tally third T true := Int.mul_one _
  constructor
  · rintro ⟨T, h⟩
    rw [e, e'] at h
    have t := tally_third T
    have c : 0 ≤ cond (third T) (2 : ℤ) 1 := by cases third T <;> decide
    have l := Int.mul_le_mul_of_nonneg_right (show 3 * tally third T true ≤ 2 ^ T by omega)
      (Int.le_of_lt (two_pow_pos n))
    refine Int.lt_of_mul_lt_mul_right ?_ (Int.le_of_lt (two_pow_pos T))
    rw [Int.mul_assoc] at l ⊢
    rw [Int.mul_comm (2 ^ n)]
    omega
  · intro h
    refine ⟨n + 2, ?_⟩
    rw [e, e']
    have t := tally_third (n + 2)
    have c : cond (third (n + 2)) (2 : ℤ) 1 ≤ 2 := by cases third (n + 2) <;> decide
    have p := two_pow_pos n
    have a := Int.mul_le_mul_of_nonneg_right (show 3 * k + 1 ≤ 2 ^ n by omega)
      (Int.le_of_lt (two_pow_pos (n + 2)))
    have b := Int.mul_le_mul_of_nonneg_right
      (show 2 ^ (n + 2) - 2 ≤ 3 * tally third (n + 2) true by omega) (Int.le_of_lt p)
    have e2 : (2 : ℤ) ^ (n + 2) = 4 * 2 ^ n := by ring
    rw [Int.add_mul, Int.one_mul, Int.mul_assoc] at a
    rw [Int.sub_mul, Int.mul_assoc, Int.mul_comm (2 ^ (n + 2))] at b
    omega

end Constructive
