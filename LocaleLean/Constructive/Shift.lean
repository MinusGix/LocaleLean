/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Constructive.Exchangeable

/-! # The zero-one law for the shift, without choice

Let `k` be positive. A sublocale of the space of coin sequences that is sent into itself when the
first `k` coins are dropped, and that has less than full measure, is null (`shift_zero_one`). So the
shift of coins is ergodic, for arbitrary regions.

If the region is inside `U` and inside `A`, consider a word `w` of `U` of length `n`. After dropping
`k * n` coins the sequence is still in `A`, and this says nothing about `w`. So the bounds for
`U` and `A` multiply exactly. A sequence has many initial words in `U`, however, and it must not get
a new chance with each of them. So it is asked to be in `A` after dropping `k * m` coins for each
`m ≤ n`.
-/

open SigmaCompleteLattice SigmaSublocale

namespace Constructive
open CoinOpen LowerValuation

theorem cover_drop_one {A : List Bool → Prop} (hA : Extends A) {v : List Bool} :
    Cover A (v.drop 1) ↔ Cover (fun w => A (w.drop 1)) v := by
  constructor
  · intro h
    cases v with
    | nil =>
      obtain ⟨m, hm⟩ := h.depth hA
      refine cover_of_depth (n := m + 1) fun u hu => hm (u.drop 1) ?_
      rw [List.length_drop, hu, Nat.add_sub_cancel]
    | cons b v =>
      obtain ⟨m, hm⟩ := h.depth hA
      exact cover_of_depth (n := m) fun u hu => hm u hu
  · intro h
    induction h with
    | base h => exact .base h
    | @glue v _ ih =>
      cases v with
      | nil => exact ih true
      | cons b v => exact .glue ih

/-- Drop the first coin, as a map of the space of coin sequences. -/
def shift : CoinOpen →σ CoinOpen where
  toFun U :=
    { mem v := U.mem (v.drop 1)
      append := fun {v} u h => by
        cases v with
        | nil => exact U.append (u.drop 1) h
        | cons b v => exact U.append u h
      glue := fun {v} h => by
        cases v with
        | nil => exact h true
        | cons b v => exact U.glue h }
  map_inf' _ _ := rfl
  map_top' := rfl
  map_bot' := rfl
  map_σSup' f := by
    apply CoinOpen.ext
    funext v
    exact propext (cover_drop_one fun _ u h => h.imp fun i => (f i).append u)

/-- Drop the first `k` coins. -/
def shifts : ℕ → CoinOpen →σ CoinOpen
  | 0 => SigmaFrameHom.id
  | k + 1 => shift.comp (shifts k)

theorem mem_shifts {U : CoinOpen} (k : ℕ) : ∀ v, (shifts k U).mem v ↔ U.mem (v.drop k) := by
  induction k with
  | zero => exact fun _ => Iff.rfl
  | succ k ih =>
    intro v
    refine (ih (v.drop 1)).trans ?_
    rw [List.drop_drop, Nat.add_comm]

theorem shifts_add (j k : ℕ) (U : CoinOpen) : shifts (j + k) U = shifts j (shifts k U) :=
  CoinOpen.ext <| funext fun v => propext <| by
    rw [mem_shifts, mem_shifts, mem_shifts, List.drop_drop]

theorem shifts_acting : IsActing shifts :=
  ⟨⟨0, fun _ => rfl⟩, fun j k => ⟨j + k, shifts_add j k⟩⟩

/-- The part that stays in `A` after dropping `k * m` coins, for each `m ≤ n`. -/
def staysShifted (k : ℕ) (A : CoinOpen) : ℕ → CoinOpen
  | 0 => A
  | n + 1 => staysShifted k A n ⊓ shifts (k * (n + 1)) A

theorem mem_staysShifted {k : ℕ} {A : CoinOpen} {n : ℕ} {v : List Bool} :
    (staysShifted k A n).mem v ↔ ∀ m, m ≤ n → A.mem (v.drop (k * m)) := by
  induction n with
  | zero =>
    refine ⟨fun h m hm => ?_, fun h => h 0 (Nat.le_refl _)⟩
    rw [Nat.le_zero.mp hm]
    exact h
  | succ n ih =>
    refine ⟨fun h m hm => ?_, fun h => ⟨ih.mpr fun m hm => h m (Nat.le_succ_of_le hm),
      (mem_shifts _ _).mpr (h _ (Nat.le_refl _))⟩⟩
    rcases Nat.lt_or_ge n m with lt | ge
    · obtain rfl := Nat.le_antisymm hm lt
      exact (mem_shifts _ _).mp h.2
    · exact ih.mp h.1 m ge

variable {k : ℕ} {Z : SigmaSublocale CoinOpen}

theorem le_shifts_mul (st : Z ≤ pullback (shifts k) Z) {A : CoinOpen} (h : Z ≤ openSub A)
    (m : ℕ) : Z ≤ openSub (shifts (k * m) A) := by
  induction m with
  | zero => exact h
  | succ m ih =>
    rw [Nat.mul_succ, Nat.add_comm, shifts_add, ← pullback_openSub]
    exact st.trans (pullback_mono _ ih)

theorem rel_staysShifted (st : Z ≤ pullback (shifts k) Z) {A : CoinOpen} (h : Z.rel ⊤ A)
    (n : ℕ) : Z.rel ⊤ (staysShifted k A n) := by
  rw [← le_openSub_iff] at h ⊢
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [staysShifted, openSub_inf]
    exact le_inf ih (le_shifts_mul st h _)

/-- The improved neighbourhood. -/
def improveShift (k : ℕ) (U A : CoinOpen) : CoinOpen :=
  σSup fun n => piece (U.mem (word n)) (word n) (staysShifted k A (word n).length)

/-! ### The measure of the improved neighbourhood -/

section Finite
variable (k : ℕ) (u a : List Bool → Bool)

/-- An upper bound for the indicator of the improved neighbourhood. -/
def shiftBound : ℕ → List Bool → ℤ
  | 0, v => fresh u 0 (v.take 0) * ind (a (v.drop (k * 0)))
  | n + 1, v => shiftBound n v + fresh u (n + 1) (v.take (n + 1)) * ind (a (v.drop (k * (n + 1))))

variable {k u a} {i T : ℕ}
  (mono : ∀ n w, n < i → w.length = n + 1 → u (w.take n) = true → u w = true) (hT : i ≤ T)
include mono hT

theorem fresh_take_nonneg {n : ℕ} (hn : n ≤ i) {v : List Bool} (hv : v.length = T) :
    0 ≤ fresh u n (v.take n) :=
  (fresh_cases mono hn (List.length_take_of_le (by omega))).1

theorem shiftBound_nonneg {n : ℕ} (hn : n ≤ i) {v : List Bool} (hv : v.length = T) :
    0 ≤ shiftBound k u a n v := by
  induction n with
  | zero => exact Int.mul_nonneg (fresh_take_nonneg mono hT hn hv) (ind_nonneg _)
  | succ n ih =>
    exact Int.add_nonneg (ih (by omega))
      (Int.mul_nonneg (fresh_take_nonneg mono hT hn hv) (ind_nonneg _))

theorem le_shiftBound {m : ℕ} (hm : m ≤ i) {v : List Bool} (hv : v.length = T) : ∀ n, n ≤ m →
    u (v.take n) = true → (∀ j, j ≤ n → a (v.drop (k * j)) = true) →
      1 ≤ shiftBound k u a m v := by
  induction m with
  | zero =>
    intro n hn hu hs
    obtain rfl := Nat.le_zero.mp hn
    rw [shiftBound, fresh, hu, hs 0 (Nat.le_refl _)]
    decide
  | succ m ih =>
    intro n hn hu hs
    have b0 := shiftBound_nonneg (a := a) (k := k) mono hT (by omega : m ≤ i) hv
    have s0 := Int.mul_nonneg (fresh_take_nonneg mono hT hm hv)
      (ind_nonneg (a (v.drop (k * (m + 1)))))
    rw [shiftBound]
    rcases Nat.lt_or_ge n (m + 1) with lt | ge
    · have := ih (by omega) n (by omega) hu hs
      omega
    · obtain rfl := Nat.le_antisymm hn ge
      cases l : u (v.take m) with
      | true =>
        have := ih (by omega) m (Nat.le_refl _) l fun j hj => hs j (Nat.le_succ_of_le hj)
        omega
      | false =>
        have e : fresh u (m + 1) (v.take (m + 1)) = 1 := by
          rw [fresh, hu, List.take_take, Nat.min_eq_left (Nat.le_succ m), l]
          rfl
        rw [e, hs _ (Nat.le_refl _)]
        change 1 ≤ _ + 1 * 1
        omega

omit hT in
/-- **What comes after `k * n` coins is independent of the first `n`.** -/
theorem total_fresh_mul (hk : 0 < k) {n e : ℕ} (hn : n ≤ i) (hkT : k * n ≤ T) {q : ℤ}
    (ha : total (T - k * n) (fun v => ind (a v)) * 2 ^ e ≤ q * 2 ^ (T - k * n)) :
    total T (fun v => fresh u n (v.take n) * ind (a (v.drop (k * n)))) * 2 ^ e ≤
      q * total T fun v => fresh u n (v.take n) := by
  have le : n ≤ k * n := Nat.le_mul_of_pos_left n hk
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hkT
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le le
  rw [hr, Nat.add_sub_cancel_left] at ha
  let α := total r fun v => ind (a v)
  let F := total (k * n) fun x => fresh u n (x.take n)
  have take (x : List Bool) (hx : x.length = k * n) (v : List Bool) :
      (x ++ v).take n = x.take n := List.take_append_of_le_length (by omega)
  have F0 : 0 ≤ F := total_nonneg fun x hx =>
    (fresh_cases mono hn (List.length_take_of_le (by omega))).1
  have e1 : total T (fun v => fresh u n (v.take n) * ind (a (v.drop (k * n)))) = α * F := by
    rw [hr, total_append, ← total_mul]
    refine total_congr fun x hx => ?_
    rw [total_congr (g := fun v => fresh u n (x.take n) * ind (a v)) fun v _ => by
      rw [take x hx, List.drop_left' hx], total_mul, Int.mul_comm]
  have e2 : total T (fun v => fresh u n (v.take n)) = 2 ^ r * F := by
    rw [hr, total_append, ← total_mul]
    refine total_congr fun x hx => ?_
    rw [total_congr (g := fun _ => fresh u n (x.take n)) fun v _ => by rw [take x hx],
      total_const, Int.mul_comm]
  have h := Int.mul_le_mul_of_nonneg_right ha F0
  rw [e1, e2]
  refine Int.le_trans (Int.le_of_eq ?_) (Int.le_trans h (Int.le_of_eq ?_))
  · change α * F * 2 ^ e = α * 2 ^ e * F
    ring
  · ring

omit hT in
theorem total_shiftBound (hk : 0 < k) {e : ℕ} {q : ℤ} (hkT : k * i ≤ T)
    (ha : ∀ r, r ≤ T → total r (fun v => ind (a v)) * 2 ^ e ≤ q * 2 ^ r) {n : ℕ} (hn : n ≤ i) :
    total T (shiftBound k u a n) * 2 ^ e ≤ q * total T fun v => ind (u (v.take n)) := by
  have step {n : ℕ} (hn : n ≤ i) := total_fresh_mul (a := a) mono hk (e := e) (q := q) hn
    (Nat.le_trans (Nat.mul_le_mul_left k hn) hkT) (ha _ (Nat.sub_le _ _))
  induction n with
  | zero => exact step hn
  | succ n ih =>
    have h1 := ih (by omega)
    have h2 := step hn
    have b : total T (shiftBound k u a (n + 1)) = total T (shiftBound k u a n) +
        total T fun v => fresh u (n + 1) (v.take (n + 1)) * ind (a (v.drop (k * (n + 1)))) :=
      total_add _ _ _
    have t : total T (fun v => ind (u (v.take (n + 1)))) =
        total T (fun v => fresh u (n + 1) (v.take (n + 1))) +
          total T fun v => ind (u (v.take n)) := by
      rw [← total_add]
      refine total_congr fun v _ => ?_
      rw [fresh, List.take_take, Nat.min_eq_left (Nat.le_succ n)]
      ring
    rw [b, t, Int.add_mul, Int.mul_add]
    omega

end Finite

/-- The improved neighbourhood, seen from words of length at most `i`. -/
def ShiftedTo (k i : ℕ) (U A : CoinOpen) (v : List Bool) : Prop :=
  ∃ w, w.length ≤ i ∧ w <+: v ∧ U.mem w ∧ (staysShifted k A w.length).mem v

/-- The count behind `AtMost.improveShift`. -/
theorem many_shiftedTo {U A : CoinOpen} {m n : ℕ} {p q : ℤ} (hU : AtMost U.mem m p)
    (hA : AtMost A.mem n q) (hk : 0 < k) {i T : ℕ} (hT : k * i ≤ T) {c : ℤ}
    (h : Many (ShiftedTo k i U A) T c) : c * 2 ^ (m + n) ≤ p * q * 2 ^ T := by
  refine Decidable.byContradiction fun no => ?_
  refine not_not_decides U.mem (shortWords i) fun ⟨u, hu⟩ => ?_
  refine not_not_decides A.mem (shortWords T) fun ⟨a, ha⟩ => no ?_
  clear no
  have hi : i ≤ T := Nat.le_trans (Nat.le_mul_of_pos_left i hk) hT
  have mono (n : ℕ) (w : List Bool) (hn : n < i) (hw : w.length = n + 1)
      (l : u (w.take n) = true) : u w = true := by
    refine (hu w (mem_shortWords (by rw [hw]; exact hn))).mpr ?_
    have l := (hu _ (mem_shortWords (by rw [List.length_take]; omega))).mp l
    have l := U.append (w.drop n) l
    rwa [List.take_append_drop] at l
  have hc : c ≤ total T (shiftBound k u a i) := by
    refine h.le_total (fun v hv => shiftBound_nonneg mono hi (Nat.le_refl i) hv) ?_
    rintro v hv ⟨w, hw, ⟨t, rfl⟩, hUw, hAw⟩
    refine le_shiftBound mono hi (Nat.le_refl i) hv w.length hw ?_ fun j hj => ?_
    · rw [List.take_left]
      exact (hu w (mem_shortWords hw)).mpr hUw
    · exact (ha _ (mem_shortWords (by rw [List.length_drop, hv]; exact Nat.sub_le _ _))).mpr
        (mem_staysShifted.mp hAw j hj)
  let β := total T fun v => ind (u (v.take i))
  have hβ : β * 2 ^ m ≤ p * 2 ^ T := hU T β (many_total fun v hv => by
    cases l : u (v.take i) with
    | false => exact .inl (Int.le_refl _)
    | true =>
      have l := (hu _ (mem_shortWords (by rw [List.length_take]; omega))).mp l
      have l := U.append (v.drop i) l
      rw [List.take_append_drop] at l
      exact .inr ⟨Int.le_refl _, l⟩)
  have h1 := total_shiftBound (a := a) mono hk (e := n) (q := q) hT (fun r hr =>
    hA r _ (many_total fun v hv => by
      cases l : a v with
      | false => exact .inl (Int.le_refl _)
      | true => exact .inr ⟨Int.le_refl _, (ha v (mem_shortWords (by omega))).mp l⟩))
    (Nat.le_refl i)
  have h2 := mul_two_pow_le (Int.le_trans (mul_two_pow_le hc n) h1) m
  have h3 := Int.mul_le_mul_of_nonneg_left hβ hA.nonneg
  calc c * 2 ^ (m + n) = c * 2 ^ n * 2 ^ m := by ring
    _ ≤ q * β * 2 ^ m := h2
    _ = q * (β * 2 ^ m) := by ring
    _ ≤ q * (p * 2 ^ T) := h3
    _ = p * q * 2 ^ T := by ring

/-- **The bounds multiply.** -/
theorem AtMost.improveShift {U A : CoinOpen} {m n : ℕ} {p q : ℤ} (hU : AtMost U.mem m p)
    (hA : AtMost A.mem n q) (hk : 0 < k) :
    AtMost (improveShift k U A).mem (m + n) (p * q) := by
  intro l c h
  let B (v : List Bool) : Prop := ∃ w, w <+: v ∧ U.mem w ∧ (staysShifted k A w.length).mem v
  have hB : Extends B := fun v t ⟨w, hw, hU, h⟩ =>
    ⟨w, hw.trans (List.prefix_append v t), hU, (staysShifted k A _).append t h⟩
  have h' : Many (Cover B) l c := by
    refine h.mono fun v hv => ?_
    change Cover _ v at hv
    exact hv.le (U := generate _ hB) fun w ⟨i, h1, h2, h3⟩ => .base ⟨word i, h2, h1, h3⟩
  obtain ⟨d, hd⟩ := h'.of_cover hB
  have hE : Extends (ShiftedTo k (l + d) U A) := fun v t ⟨w, len, hw, hU, h⟩ =>
    ⟨w, len, hw.trans (List.prefix_append v t), hU, (staysShifted k A _).append t h⟩
  have b := (hd.mono_length (B := ShiftedTo k (l + d) U A) fun v hv ⟨w, hw, hU, h⟩ =>
    ⟨w, by rw [← hv]; exact hw.length_le, hw, hU, h⟩).refine hE (k * (l + d))
  have b := many_shiftedTo hU hA hk (Nat.le_add_left _ _) b
  refine le_of_mul_two_pow_le (m := d + k * (l + d)) ?_
  refine Int.le_trans (Int.le_of_eq ?_) (Int.le_trans b (Int.le_of_eq ?_)) <;> ring

/-! ### The zero-one law -/

/-- Repeated improvement, starting from the whole space. -/
def iterateShift (k : ℕ) (U : CoinOpen) : ℕ → CoinOpen
  | 0 => ⊤
  | n + 1 => improveShift k U (iterateShift k U n)

theorem rel_iterateShift (st : Z ≤ pullback (shifts k) Z) {U : CoinOpen} (hU : Z.rel ⊤ U)
    (n : ℕ) : Z.rel ⊤ (iterateShift k U n) := by
  induction n with
  | zero => exact Z.refl _
  | succ n ih => exact rel_pieces hU fun _ => rel_staysShifted st ih _

theorem atMost_iterateShift (hk : 0 < k) {U : CoinOpen} {m : ℕ} {q : ℤ}
    (hU : AtMost U.mem m q) (n : ℕ) : AtMost (iterateShift k U n).mem (m * n) (q ^ n) := by
  induction n with
  | zero =>
    have := not_fair_lt.mp (fair_top_le 0)
    rw [Nat.mul_zero, Int.pow_zero]
    exact this
  | succ n ih =>
    have h := hU.improveShift ih hk
    rwa [show m + m * n = m * (n + 1) by ring, show q * q ^ n = q ^ (n + 1) by ring] at h

namespace LowerValuation

/-- **The shift is ergodic, without choice.** Let `k` be positive. A sublocale of the space of coin
sequences that is sent into itself by dropping `k` coins, and that has less than full measure, is
null. -/
theorem shift_zero_one (hk : 0 < k) (st : Z ≤ pullback (shifts k) Z)
    (less : Deficient fair Z) : Null fair Z := by
  obtain ⟨U, le, less⟩ := less
  obtain ⟨m, q, hq, hU⟩ := lessThanFull_fair.mp less
  intro n
  obtain ⟨j, hj⟩ := exists_small_of_pow hU.nonneg hq (atMost_iterateShift hk hU) n
  exact ⟨iterateShift k U j, le_openSub_iff.mpr
    (rel_iterateShift st (le_openSub_iff.mp le) j), hj⟩

/-- Every open of less than full measure can be left by dropping coins, with a strategy. -/
theorem exits_shifts {U : CoinOpen} (less : LessThanFull fair U) : Exits fair shifts U :=
  (zero_one_iff shifts_acting).mpr
    (fun _ st h => shift_zero_one (k := 1) Nat.one_pos (st 1) h) U less

end LowerValuation
end Constructive
