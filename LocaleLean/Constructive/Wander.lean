/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Constructive.Rounds

/-! # The zero-one law for rules that move coins far away, without choice

Let `far N : ℕ → ℕ` be one-to-one rules such that `far N` sends the places before `N` to places
from `N` on. A sublocale of the space of coin sequences that is sent into itself by each map
`x ↦ x ∘ far N`, and that has less than full measure, is null (`wandering_zero_one`).

The rules need not be invertible and need not commute. The powers of one rule are enough if they
move every finite set of places far away (`power_zero_one`). An example is the shift of a sequence
of coins that is infinite in both directions (`two_sided_zero_one`). The rules may also be built
from exchanges of neighbouring coins (`le_pullback_farCycle`), so the law of Hewitt and Savage is
a case of this one.
-/

open SigmaCompleteLattice SigmaSublocale

namespace Constructive
open CoinOpen LowerValuation

/-! ### Rules with disjoint places -/

/-- Every place read by the first `j` rules for the first `n` coins is before `base far n j`. -/
def base (far : ℕ → ℕ → ℕ) (n : ℕ) : ℕ → ℕ
  | 0 => n
  | j + 1 => base far n j + reach (far (base far n j)) n

/-- Rules that send the first `n` places to disjoint sets of places. -/
def spread (far : ℕ → ℕ → ℕ) (n j : ℕ) : ℕ → ℕ := far (base far n j)

section Spread
variable {far : ℕ → ℕ → ℕ}

theorem base_mono (n : ℕ) {i j : ℕ} (h : i ≤ j) : base far n i ≤ base far n j := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (Nat.le_add_right _ _)

theorem spread_ne (wander : ∀ N i, i < N → N ≤ far N i) {n i j : ℕ} (hij : i < j) {p q : ℕ}
    (hp : p < n) (hq : q < n) : spread far n i p ≠ spread far n j q := by
  have h1 : spread far n i p < base far n (i + 1) :=
    Nat.lt_of_lt_of_le (fits_reach _ n p hp) (Nat.le_add_left _ _)
  have h2 : base far n j ≤ spread far n j q :=
    wander _ _ (Nat.lt_of_lt_of_le hq (base_mono (far := far) n (Nat.zero_le j)))
  exact Nat.ne_of_lt (Nat.lt_of_lt_of_le h1 (Nat.le_trans (base_mono n hij) h2))

end Spread

/-! ### The improved neighbourhood -/

/-- The number of rounds for a word of length `n`, for the precision `r`. -/
def turns (r n : ℕ) : ℕ := 2 * 2 ^ (n + 1 + r)

theorem turns_pos (r n : ℕ) : 0 < turns r n :=
  Nat.mul_pos (by decide) (Nat.pow_pos (by decide))

/-- The part of `A` that stays in `A` under many rounds of rules that spread the first `n`
places. -/
def staysFar (far : ℕ → ℕ → ℕ) (r : ℕ) (A : CoinOpen) (n : ℕ) : CoinOpen :=
  rounds (spread far n) (turns r n * turns r n) A (turns r n)

/-- The improved neighbourhood. -/
def improveFar (far : ℕ → ℕ → ℕ) (r : ℕ) (U A : CoinOpen) : CoinOpen :=
  σSup fun k => piece (U.mem (word k)) (word k) (below (staysFar far r A) ((word k).length + 1))

/-- The test for `staysFar`, if `a` tests the words of length `m`. -/
def farTest (far : ℕ → ℕ → ℕ) (r m : ℕ) (a : List Bool → Bool) (n : ℕ) : List Bool → Bool :=
  holds (spread far n) (turns r n * turns r n) m a (turns r n)

/-- How many coins the test looks at. -/
def farLength (far : ℕ → ℕ → ℕ) (r m n : ℕ) : ℕ :=
  lengths (spread far n) (turns r n * turns r n) m (turns r n)

/-- The improved neighbourhood, seen from words of length at most `i`, with tests that look at the
first `m` coins. -/
def FarTo (far : ℕ → ℕ → ℕ) (r i : ℕ) (U A : CoinOpen) (m : ℕ) (v : List Bool) : Prop :=
  ∃ w, w.length ≤ i ∧ w <+: v ∧ U.mem w ∧ ∀ n, n < w.length + 1 → ∀ a, Accepts A m a → ∀ u,
    farLength far r m n ≤ (v ++ u).length → farTest far r m a n (v ++ u) = true

theorem exists_le_all (f : ℕ → ℕ) (n : ℕ) : ∃ T, ∀ i, i < n → f i ≤ T := by
  obtain ⟨T, h⟩ := late_below (P := fun i T => f i ≤ T) n fun i _ => ⟨f i, fun _ h => h⟩
  exact ⟨T, h T (Nat.le_refl T)⟩

section Law
variable {far : ℕ → ℕ → ℕ} (inj : ∀ N i j, far N i = far N j → i = j)
  (wander : ∀ N i, i < N → N ≤ far N i)
include inj wander

/-- The count behind `AtMost.improveFar`. -/
theorem many_farTo {U A : CoinOpen} {m n : ℕ} {p q : ℤ} (hU : AtMost U.mem m p)
    (hA : AtMost A.mem n q) {r j : ℕ} (e : r + j = m + n) {i l T : ℕ} (hi : i ≤ l)
    (hT : ∀ k, k < i + 1 → farLength far r l k ≤ T) {c : ℤ}
    (h : Many (FarTo far r i U A l) T c) : c * 2 ^ (m + n) ≤ (p * q + 2 ^ j) * 2 ^ T := by
  refine Decidable.byContradiction fun no => ?_
  refine not_not_decides A.mem (words l) fun ⟨a, ha⟩ => no ?_
  clear no
  have lT : l ≤ T := Nat.le_trans (lengths_mono _ _ l (Nat.zero_le _)) (hT 0 (Nat.succ_pos i))
  refine many_mul_le hU e (Nat.le_trans hi lT)
    (c := fun k v => allBelow (fun k => farTest far r l a k v) (k + 1))
    (α := total T fun v => ind (a (v.take l))) (fun k v _ _ h => ?_)
    (total_nonneg fun _ _ => ind_nonneg _) (hA T _ (many_total fun v hv => ?_))
    (fun k hk x hx => ?_) h ?_
  · exact (Bool.and_eq_true _ _ ▸ h).1
  · cases k : a (v.take l) with
    | false => exact .inl (Int.le_refl _)
    | true =>
      have k := (ha _ (mem_words (List.length_take_of_le (by rw [hv]; exact lT)))).mp k
      have k := A.append (v.drop l) k
      rw [List.take_append_drop] at k
      exact .inr ⟨Int.le_refl _, k⟩
  · have b := rounds_indep (h := spread far k) (a := a) (fun _ => inj _)
      (fun _ _ hij _ _ _ hp hq => spread_ne wander hij hp hq) (turns_pos r k)
      (Nat.le_trans hk hi) (hT k (Nat.lt_succ_of_le hk)) hx
    have kT := Nat.le_trans (Nat.le_trans hk hi) lT
    have le : total T (fun v => ind (allBelow (fun k => farTest far r l a k v) (k + 1)) *
        x (v.take k)) ≤ total T fun v => ind (farTest far r l a k v) * x (v.take k) :=
      total_mono fun v hv => Int.mul_le_mul_of_nonneg_right
        (ind_mono fun h => allBelow_iff.mp h k (Nat.lt_succ_self k))
        (hx _ (List.length_take_of_le (by rw [hv]; exact kT))).1
    have le := Int.mul_le_mul_of_nonneg_left (Int.sub_le_sub_right
      (Int.mul_le_mul_of_nonneg_right le (Int.le_of_lt (two_pow_pos T)))
      (total T (fun v => x (v.take k)) * total T fun v => ind (a (v.take l))))
      (Int.le_of_lt (two_pow_pos (k + 1 + r)))
    refine Int.le_trans le (Int.le_of_mul_le_mul_left ?_ (by decide : (0 : ℤ) < 2))
    refine Int.le_trans (Int.le_of_eq ?_) b
    rw [turns, Int.natCast_mul, Int.natCast_pow, ← Int.mul_assoc]
    rfl
  · rintro v hv ⟨w, hw, ⟨t, rfl⟩, hUw, hAw⟩
    refine ⟨w.length, hw, by rwa [List.take_left], allBelow_iff.mpr fun k hk => ?_⟩
    have b := hAw k hk a (fun w hw => (ha w (mem_words hw)).mpr) [] (by
      rw [List.append_nil, hv]
      exact hT k (Nat.lt_of_lt_of_le hk (Nat.succ_le_succ hw)))
    rwa [List.append_nil] at b

/-- **The bounds multiply, up to an error chosen in advance.** The error is
`2 ^ j / 2 ^ (m + n) = 1 / 2 ^ r`. -/
theorem AtMost.improveFar {U A : CoinOpen} {m n : ℕ} {p q : ℤ} (hU : AtMost U.mem m p)
    (hA : AtMost A.mem n q) {r j : ℕ} (e : r + j = m + n) :
    AtMost (improveFar far r U A).mem (m + n) (p * q + 2 ^ j) := by
  intro l c h
  let B (v : List Bool) : Prop := ∃ w, w <+: v ∧ U.mem w ∧
    (below (staysFar far r A) (w.length + 1)).mem v
  have hB : Extends B := fun v t ⟨w, hw, hU, h⟩ =>
    ⟨w, hw.trans (List.prefix_append v t), hU, (below _ _).append t h⟩
  have h' : Many (Cover B) l c := by
    refine h.mono fun v hv => ?_
    change Cover _ v at hv
    exact hv.le (U := generate _ hB) fun w ⟨i, h1, h2, h3⟩ => .base ⟨word i, h2, h1, h3⟩
  obtain ⟨d, hd⟩ := h'.of_cover hB
  obtain ⟨m₀, late⟩ := Many.late (P := FarTo far r (l + d) U A) (hd.mono_length fun v hv
    ⟨w, hw, hU, h⟩ => by
      obtain ⟨m₀, late⟩ := late_below (w.length + 1) fun k hk =>
        late_holds _ _ A _ (mem_below h k hk)
      exact ⟨m₀, fun m hm => ⟨w, by rw [← hv]; exact hw.length_le, hw, hU, late m hm⟩⟩)
  have late := late (m₀ + (l + d)) (Nat.le_add_right _ _)
  obtain ⟨T, hT⟩ := exists_le_all (farLength far r (m₀ + (l + d))) (l + d + 1)
  have hE : Extends (FarTo far r (l + d) U A (m₀ + (l + d))) := fun v t ⟨w, len, hw, hU, h⟩ =>
    ⟨w, len, hw.trans (List.prefix_append v t), hU, fun k hk a ha u => by
      rw [List.append_assoc]
      exact h k hk a ha _⟩
  have k := many_farTo inj wander hU hA e (Nat.le_add_left _ _)
    (fun k hk => Nat.le_trans (hT k hk) (Nat.le_add_left _ _)) (late.refine hE T)
  refine le_of_mul_two_pow_le (m := d + T) ?_
  refine Int.le_trans (Int.le_of_eq ?_) (Int.le_trans k (Int.le_of_eq ?_)) <;> ring

omit inj wander in
/-- Repeated improvement, starting from the whole space. -/
def iterateFar (far : ℕ → ℕ → ℕ) (r : ℕ) (U : CoinOpen) : ℕ → CoinOpen
  | 0 => ⊤
  | k + 1 => improveFar far r U (iterateFar far r U k)

theorem atMost_iterateFar {U : CoinOpen} {m : ℕ} {q : ℤ} (hq : q ≤ 2 ^ m)
    (hU : AtMost U.mem m q) (r k : ℕ) :
    AtMost (iterateFar far r U k).mem (m * k + r) (q ^ k * 2 ^ r + k * 2 ^ (m * k)) := by
  induction k with
  | zero =>
    rw [Nat.mul_zero, Nat.zero_add]
    refine AtMost.mono (not_fair_lt.mp (fair_top_le r)) (Int.le_of_eq ?_)
    rw [Int.natCast_zero]
    ring
  | succ k ih =>
    exact .of_step hq (hU.improveFar inj wander ih (r := r) (j := m * (k + 1)) (by ring))

omit inj wander in
theorem Meets.iterateFar {F : CoinOpen → Prop} (hF : Meets F)
    (st : ∀ N U, F U → F (reindex (far N) U)) {U : CoinOpen}
    (pieces : ∀ B : ℕ → CoinOpen, (∀ n, F (B n)) →
      F (σSup fun n => piece (U.mem (word n)) (word n) (B n))) (r k : ℕ) :
    F (iterateFar far r U k) := by
  induction k with
  | zero => exact hF.top
  | succ k ih => exact pieces _ fun _ => hF.below (fun _ => hF.rounds (fun _ => st _) ih _ _) _

namespace LowerValuation

/-- The law, for a family `F` of opens that is closed under the steps of the proof. The family of
all open neighbourhoods of a sublocale is one example. -/
theorem wandering_of_family {F : CoinOpen → Prop} (hF : Meets F)
    (st : ∀ N U, F U → F (reindex (far N) U)) {U : CoinOpen}
    (pieces : ∀ B : ℕ → CoinOpen, (∀ n, F (B n)) →
      F (σSup fun n => piece (U.mem (word n)) (word n) (B n)))
    (less : LessThanFull fair U) (n : ℕ) : ∃ V, F V ∧ Small fair n V := by
  obtain ⟨m, q, hq, hU⟩ := lessThanFull_fair.mp less
  obtain ⟨r, k, hk⟩ := exists_small_of_error hU.nonneg hq
    (atMost_iterateFar inj wander (Int.le_of_lt hq) hU) n
  exact ⟨_, hF.iterateFar st pieces r k, hk⟩

/-- The law, for a sublocale whose open neighbourhoods are sent to open neighbourhoods. -/
theorem wandering_of_opens {Z : SigmaSublocale CoinOpen}
    (st : ∀ N U, Z ≤ openSub U → Z ≤ openSub (reindex (far N) U))
    (less : Deficient fair Z) : Null fair Z := by
  obtain ⟨U, le, less⟩ := less
  refine wandering_of_family (F := fun V => Z ≤ openSub V) inj wander
    ⟨by rw [openSub_top]; exact le_top, fun h k => by rw [openSub_inf]; exact le_inf h k⟩ st
    (fun B hB => le_openSub_iff.mpr (rel_pieces (le_openSub_iff.mp le) fun n =>
      le_openSub_iff.mp (hB n))) less

/-- **The zero-one law for rules that move coins far away, without choice.** Let `far N` be
one-to-one rules that send the places before `N` to places from `N` on. A sublocale of the space of
coin sequences that these rules send into itself, and that has less than full measure, is null. -/
theorem wandering_zero_one {Z : SigmaSublocale CoinOpen}
    (st : ∀ N, Z ≤ pullback (reindex (far N)) Z) (less : Deficient fair Z) : Null fair Z :=
  wandering_of_opens inj wander (fun N U h => by
    rw [← pullback_openSub]
    exact (st N).trans (pullback_mono _ h)) less

end LowerValuation
end Law

/-! ### The powers of one rule -/

theorem reindex_id : reindex (fun i => i) = SigmaFrameHom.id := by
  refine SigmaFrameHom.ext fun U => le_antisymm (fun v h => ?_) fun v h =>
    mem_reindex_of_pick (m := v.length) (fun _ h => h) (by rwa [pick_id])
  obtain ⟨m, h⟩ := mem_reindex.mp h
  refine Code.mem_of_later m fun u hu => ?_
  have le : m ≤ (v ++ u).length := by rw [List.length_append]; omega
  have k := h u fun i hi => Nat.lt_of_lt_of_le hi le
  rw [← take_eq_pick le] at k
  have k := U.append ((v ++ u).drop m) k
  rwa [List.take_append_drop] at k

/-- Rules that send a sublocale into itself can be composed. -/
theorem le_pullback_comp {Z : SigmaSublocale CoinOpen} {σ ρ : ℕ → ℕ}
    (hσ : Z ≤ pullback (reindex σ) Z) (hρ : Z ≤ pullback (reindex ρ) Z) :
    Z ≤ pullback (reindex fun i => σ (ρ i)) Z := by
  rw [← show (reindex σ).comp (reindex ρ) = reindex fun i => σ (ρ i) from
    SigmaFrameHom.ext (reindex_comp σ ρ), pullback_comp]
  exact hσ.trans (pullback_mono _ hρ)

theorem le_pullback_id (Z : SigmaSublocale CoinOpen) : Z ≤ pullback (reindex fun i => i) Z := by
  rw [reindex_id, pullback_id]

/-- Use a rule `k` times. -/
def power (σ : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, i => i
  | k + 1, i => power σ k (σ i)

theorem power_injective {σ : ℕ → ℕ} (inj : ∀ i j, σ i = σ j → i = j) (k : ℕ) :
    ∀ i j, power σ k i = power σ k j → i = j := by
  induction k with
  | zero => exact fun _ _ h => h
  | succ k ih => exact fun i j h => inj i j (ih _ _ h)

/-- A set of rules that is closed under composition contains the powers of its members. -/
theorem power_mem {S : (ℕ → ℕ) → Prop} (one : S fun i => i)
    (comp : ∀ σ ρ, S σ → S ρ → S fun i => σ (ρ i)) {σ : ℕ → ℕ} (h : S σ) (k : ℕ) :
    S (power σ k) := by
  induction k with
  | zero => exact one
  | succ k ih => exact comp (power σ k) σ ih h

theorem le_pullback_power {σ : ℕ → ℕ} {Z : SigmaSublocale CoinOpen}
    (st : Z ≤ pullback (reindex σ) Z) (k : ℕ) : Z ≤ pullback (reindex (power σ k)) Z :=
  power_mem (S := fun σ => Z ≤ pullback (reindex σ) Z) (le_pullback_id Z)
    (fun _ _ => le_pullback_comp) st k

namespace LowerValuation

/-- **The law for one rule.** Let `σ` be a one-to-one rule such that some power of it sends the
places before `N` to places from `N` on, for each `N`. A sublocale that `σ` sends into itself, and
that has less than full measure, is null. -/
theorem power_zero_one {σ : ℕ → ℕ} (inj : ∀ i j, σ i = σ j → i = j) {time : ℕ → ℕ}
    (wander : ∀ N i, i < N → N ≤ power σ (time N) i) {Z : SigmaSublocale CoinOpen}
    (st : Z ≤ pullback (reindex σ) Z) (less : Deficient fair Z) : Null fair Z :=
  wandering_zero_one (far := fun N => power σ (time N)) (fun _ => power_injective inj _) wander
    (fun _ => le_pullback_power st _) less

end LowerValuation

/-! ### Sequences that are infinite in both directions -/

/-- The integer at a place, in the order `0, -1, 1, -2, 2, …`. -/
def spot (i : ℕ) : ℤ := if i % 2 = 0 then (i / 2 : ℕ) else -((i / 2 : ℕ) : ℤ) - 1

/-- The place of an integer. -/
def place (z : ℤ) : ℕ := if 0 ≤ z then 2 * z.toNat else 2 * (-z).toNat - 1

theorem spot_place (z : ℤ) : spot (place z) = z := by
  unfold spot place
  split <;> split <;> omega

theorem place_spot (i : ℕ) : place (spot i) = i := by
  unfold spot place
  split <;> split <;> omega

/-- Read the coin `z` steps further on. -/
def slide (z : ℤ) (i : ℕ) : ℕ := place (spot i + z)

/-- The coin at the integer `n` is replaced by the coin at `n + z`. -/
theorem spot_slide (z : ℤ) (i : ℕ) : spot (slide z i) = spot i + z := spot_place _

theorem slide_injective (z : ℤ) (i j : ℕ) (h : slide z i = slide z j) : i = j := by
  have h : spot i + z = spot j + z := by
    rw [← spot_place (spot i + z), ← spot_place (spot j + z)]
    exact congrArg spot h
  have h : spot i = spot j := by omega
  rw [← place_spot i, ← place_spot j, h]

theorem power_slide (z : ℤ) (k : ℕ) : ∀ i, power (slide z) k i = place (spot i + k * z) := by
  induction k with
  | zero => exact fun i => by rw [Int.natCast_zero, Int.zero_mul, Int.add_zero, place_spot]; rfl
  | succ k ih =>
    intro i
    rw [power, ih, slide, spot_place, Int.natCast_add, Int.add_mul, Int.add_assoc,
      Int.add_comm z]
    exact congrArg (fun y => place (spot i + (k * z + y))) (Int.one_mul z).symm

theorem slide_wanders {z : ℤ} (nz : z ≠ 0) (N i : ℕ) (h : i < N) :
    N ≤ power (slide z) N i := by
  rw [power_slide]
  have hs : 2 * spot i ≤ i ∧ -(i + 1 : ℤ) ≤ 2 * spot i := by
    unfold spot
    constructor <;> split <;> omega
  have hN : (0 : ℤ) ≤ N := Int.natCast_nonneg N
  have hz : (N : ℤ) ≤ N * z ∨ (N : ℤ) * z ≤ -N := by
    rcases Int.lt_or_gt_of_ne nz with neg | pos
    · refine .inr ?_
      have := Int.mul_le_mul_of_nonneg_left (Int.le_sub_one_of_lt neg) hN
      rwa [Int.zero_sub, Int.mul_neg, Int.mul_one] at this
    · refine .inl ?_
      have := Int.mul_le_mul_of_nonneg_left (Int.add_one_le_of_lt pos) hN
      rwa [Int.zero_add, Int.mul_one] at this
  generalize (N : ℤ) * z = y at hz
  unfold place
  rcases hz with hz | hz <;> split <;> omega

namespace LowerValuation

/-- **The two-sided shift is ergodic, without choice.** Let `z` be a nonzero integer. For coins
indexed by the integers, a sublocale that is sent into itself when all coins move by `z`, and that
has less than full measure, is null. -/
theorem two_sided_zero_one {z : ℤ} (nz : z ≠ 0) {Z : SigmaSublocale CoinOpen}
    (st : Z ≤ pullback (reindex (slide z)) Z) (less : Deficient fair Z) : Null fair Z :=
  power_zero_one (slide_injective z) (time := fun N => N) (slide_wanders nz) st less

end LowerValuation

theorem shift_wanders {j : ℕ} (hj : 0 < j) (N i : ℕ) (_ : i < N) : N ≤ power (· + j) N i := by
  have p (n : ℕ) : ∀ i, power (· + j) n i = i + n * j := by
    induction n with
    | zero => exact fun i => by rw [Nat.zero_mul]; rfl
    | succ n ih => exact fun i => by rw [power, ih, Nat.succ_mul]; omega
  rw [p]
  exact Nat.le_trans (Nat.le_mul_of_pos_right N hj) (Nat.le_add_left _ _)

/-! ### Exchanges of neighbours move coins far away -/

/-- Exchange the places `k` and `k + 1`. -/
def exch (k i : ℕ) : ℕ := if i = k then k + 1 else if i = k + 1 then k else i

theorem exch_succ (k i : ℕ) : exch (k + 1) (i + 1) = exch k i + 1 := by
  unfold exch
  split <;> split <;> (try split) <;> (try split) <;> omega

theorem adj_eq_pick {k : ℕ} : ∀ {v : List Bool}, k + 2 ≤ v.length →
    adj k v = pick (exch k) v.length v := by
  induction k with
  | zero =>
    intro v h
    match v, h with
    | a :: b :: v, _ =>
      refine congrArg (b :: a :: ·) ?_
      conv_lhs => rw [← pick_id v]
      exact pick_congr fun i _ => rfl
  | succ k ih =>
    intro v h
    match v, h with
    | a :: v, h =>
      refine congrArg (a :: ·) ((ih (Nat.le_of_succ_le_succ h)).trans ?_)
      exact pick_congr fun i _ => by rw [exch_succ]; rfl

theorem fits_exch {k T : ℕ} (h : k + 2 ≤ T) : Fits (exch k) T T := fun i hi => by
  unfold exch
  split
  · omega
  · split <;> omega

/-- **Exchanging two neighbours is reading by a rule.** -/
theorem swaps_eq_reindex (k : ℕ) : swaps k = reindex (exch k) := by
  refine SigmaFrameHom.ext fun U => le_antisymm (fun v h => ?_) fun v h => ?_
  · refine Code.mem_of_later (k + 2) fun u hu => ?_
    have long : k + 2 ≤ (v ++ u).length := by rw [List.length_append]; omega
    have l := h u long
    rw [adj_eq_pick long] at l
    exact mem_reindex_of_pick (fits_exch long) l
  · obtain ⟨m, h⟩ := mem_reindex.mp h
    obtain ⟨T, hT⟩ := exists_fits (exch k) m
    refine Code.mem_of_later (k + 2 + m + T) fun u hu => ?_
    have long : k + 2 + m + T ≤ (v ++ u).length := by rw [List.length_append]; omega
    have l := h u (hT.mono (Nat.le_refl _) (by omega))
    rw [mem_swaps (by omega), adj_eq_pick (by omega)]
    rw [← Code.out_rule] at l ⊢
    exact Code.mem_out_mono (by omega) l

/-- Move the places before `M` up by one, and `M` to the front. -/
def cycle : ℕ → ℕ → ℕ
  | 0, i => i
  | M + 1, i => cycle M (exch M i)

theorem cycle_eq (M : ℕ) : ∀ i, cycle M i = if i < M then i + 1 else if i = M then 0 else i := by
  induction M with
  | zero => intro i; rw [cycle]; split <;> (try split) <;> omega
  | succ M ih =>
    intro i
    rw [cycle, ih]
    unfold exch
    split <;> split <;> split <;> (try split) <;> (try split) <;> omega

theorem cycle_injective (M i j : ℕ) (h : cycle M i = cycle M j) : i = j := by
  rw [cycle_eq, cycle_eq] at h
  split at h <;> split at h <;> (try split at h) <;> (try split at h) <;> omega

theorem power_cycle {M : ℕ} (n : ℕ) : ∀ i, i + n ≤ M → power (cycle M) n i = i + n := by
  induction n with
  | zero => exact fun _ _ => rfl
  | succ n ih =>
    intro i h
    rw [power, cycle_eq, ite_eq_left (by omega), ih _ (by omega)]
    omega

theorem cycle_mem {S : (ℕ → ℕ) → Prop} (one : S fun i => i)
    (comp : ∀ σ ρ, S σ → S ρ → S fun i => σ (ρ i)) (h : ∀ k, S (exch k)) (M : ℕ) :
    S (cycle M) := by
  induction M with
  | zero => exact one
  | succ M ih => exact comp (cycle M) (exch M) ih (h M)

/-- The rules that move the first `N` places up by `N`, using exchanges of neighbours. -/
def farCycle (N : ℕ) : ℕ → ℕ := power (cycle (2 * N)) N

theorem farCycle_injective (N : ℕ) : ∀ i j, farCycle N i = farCycle N j → i = j :=
  power_injective (cycle_injective _) N

theorem farCycle_wanders (N i : ℕ) (h : i < N) : N ≤ farCycle N i := by
  rw [farCycle, power_cycle N i (by omega)]
  exact Nat.le_add_left _ _

/-- A set of rules that is closed under composition and contains the exchanges of neighbours
contains rules that move coins far away. -/
theorem farCycle_mem {S : (ℕ → ℕ) → Prop} (one : S fun i => i)
    (comp : ∀ σ ρ, S σ → S ρ → S fun i => σ (ρ i)) (h : ∀ k, S (exch k)) (N : ℕ) :
    S (farCycle N) := power_mem one comp (cycle_mem one comp h _) N

/-- A sublocale that is stable under exchanging neighbours is sent into itself by rules that move
coins far away. -/
theorem le_pullback_farCycle {Z : SigmaSublocale CoinOpen} (st : Stable swaps Z) (N : ℕ) :
    Z ≤ pullback (reindex (farCycle N)) Z :=
  farCycle_mem (S := fun σ => Z ≤ pullback (reindex σ) Z) (le_pullback_id Z)
    (fun _ _ => le_pullback_comp) (fun k => swaps_eq_reindex k ▸ st k) N

end Constructive
