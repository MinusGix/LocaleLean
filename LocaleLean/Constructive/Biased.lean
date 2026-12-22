/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Constructive.Wander

/-! # Zero-one laws for biased coins, without choice

Cut a sequence of fair coins into blocks of `k` coins, and compute one new coin from each block by a
test `t`. The new coins are independent, and each shows heads with chance `heads t k / 2 ^ k`
(`chances_snoc`, `blockLaw_cylinder`). Every fraction `a / 2 ^ k` occurs (`heads_below`).

A rule that moves the new coins is the shadow of a rule that moves the blocks (`stretch`). So the
zero-one laws for fair coins give the laws for these coins (`block_wandering_zero_one`,
`block_two_sided_zero_one`, `block_exchangeable_zero_one`). Nothing has to be counted again: the
laws pass along the map from fair to biased coins, because it is proper.
-/

open SigmaCompleteLattice SigmaSublocale

namespace Constructive
open CoinOpen LowerValuation

/-! ### Coins computed from blocks -/

/-- Compute each new coin from a block of `k` coins. -/
def blockCode (t : List Bool → Bool) (k : ℕ) : Code where
  letter i v := t ((v.drop (k * i)).take k)
  bound i := k * i + k
  settled i v u h := by
    rw [List.drop_append_of_le_length (Nat.le_trans (Nat.le_add_right _ _) h),
      List.take_append_of_le_length (by rw [List.length_drop]; omega)]

/-- The law of the new coins. -/
def blockLaw (t : List Bool → Bool) (k : ℕ) : LowerValuation CoinOpen :=
  fair.map (blockCode t k).hom

/-- The rule for the old coins that moves the blocks by `σ`. -/
def stretch (k : ℕ) (σ : ℕ → ℕ) (p : ℕ) : ℕ := k * σ (p / k) + p % k

section Stretch
variable {k : ℕ} (hk : 0 < k) {σ : ℕ → ℕ}
include hk

theorem stretch_block (i : ℕ) {j : ℕ} (hj : j < k) : stretch k σ (k * i + j) = k * σ i + j := by
  rw [stretch, Nat.mul_add_div hk, Nat.div_eq_of_lt hj, Nat.add_zero, Nat.mul_add_mod,
    Nat.mod_eq_of_lt hj]

theorem stretch_div (p : ℕ) : stretch k σ p / k = σ (p / k) := by
  rw [stretch, Nat.mul_add_div hk, Nat.div_eq_of_lt (Nat.mod_lt p hk), Nat.add_zero]

omit hk in
theorem stretch_mod (p : ℕ) : stretch k σ p % k = p % k := by
  rw [stretch, Nat.mul_add_mod, Nat.mod_mod]

theorem stretch_injective (inj : ∀ i j, σ i = σ j → i = j) (p q : ℕ)
    (h : stretch k σ p = stretch k σ q) : p = q := by
  have d := congrArg (· / k) h
  have m := congrArg (· % k) h
  change stretch k σ p / k = stretch k σ q / k at d
  change stretch k σ p % k = stretch k σ q % k at m
  rw [stretch_div hk, stretch_div hk] at d
  rw [stretch_mod, stretch_mod] at m
  rw [← Nat.div_add_mod p k, ← Nat.div_add_mod q k, inj _ _ d, m]

theorem stretch_wanders {N : ℕ} (wander : ∀ i, i < N → N ≤ σ i) (p : ℕ) (hp : p < N) :
    N ≤ stretch k σ p :=
  Nat.le_trans (wander _ (Nat.lt_of_le_of_lt (Nat.div_le_self p k) hp))
    (Nat.le_trans (Nat.le_mul_of_pos_left _ hk) (Nat.le_add_right _ _))

theorem power_stretch (n : ℕ) : ∀ p, power (stretch k σ) n p = stretch k (power σ n) p := by
  induction n with
  | zero => exact fun p => (Nat.div_add_mod p k).symm
  | succ n ih =>
    intro p
    rw [power, ih, stretch, stretch_div hk, stretch_mod]
    rfl

omit hk in
theorem getD_drop (m i : ℕ) (v : List Bool) : (v.drop m).getD i false = v.getD (m + i) false := by
  induction m generalizing v with
  | zero => rw [Nat.zero_add]; rfl
  | succ m ih =>
    cases v with
    | nil => rfl
    | cons b v => rw [Nat.add_right_comm]; exact ih v

/-- **Moving the blocks moves the new coins.** -/
theorem reindex_stretch (t : List Bool → Bool) :
    (reindex (stretch k σ)).comp (blockCode t k).hom =
      (blockCode t k).hom.comp (reindex σ) := by
  refine SigmaFrameHom.ext fun U => (Code.hom_comp U).trans (Eq.trans ?_ (Code.hom_comp U).symm)
  refine congrArg (· U) (Code.hom_congr fun i => ⟨k * σ i + k, fun v hv => ?_⟩)
  change t ((((Code.rule _).out (k * i + k) v).drop (k * i)).take k) =
    ((blockCode t k).out (σ i + 1) v).getD (σ i) false
  have e := getD_append_right ((blockCode t k).out (σ i) v) [(blockCode t k).letter (σ i) v] 0
  rw [Code.length_out] at e
  rw [Code.out, Code.out_rule, pick_add, List.drop_left' (length_pick _ _ v),
    List.take_of_length_le (Nat.le_of_eq (length_pick _ _ v))]
  refine Eq.trans ?_ e.symm
  refine congrArg t ?_
  rw [take_eq_pick (by rw [List.length_drop]; omega)]
  exact pick_congr fun j hj => by rw [getD_drop, stretch_block hk i hj]

end Stretch

/-! ### The laws -/

namespace LowerValuation
variable {k : ℕ} (hk : 0 < k) (t : List Bool → Bool) {Z : SigmaSublocale CoinOpen}
include hk

/-- **The zero-one law for biased coins and rules that move coins far away, without choice.** -/
theorem block_wandering_zero_one {far : ℕ → ℕ → ℕ} (inj : ∀ N i j, far N i = far N j → i = j)
    (wander : ∀ N i, i < N → N ≤ far N i) (st : ∀ N, Z ≤ pullback (reindex (far N)) Z)
    (less : Deficient (blockLaw t k) Z) : Null (blockLaw t k) Z :=
  (blockCode t k).isProper.zero_one (a := fun N => reindex (stretch k (far N)))
    (b := fun N => reindex (far N)) (fun _ => reindex_stretch hk t)
    (fun _ => wandering_zero_one (fun N => stretch_injective hk (inj N))
      fun N => stretch_wanders hk (wander N)) st less

/-- The law for one rule, some power of which moves the first `N` coins far away for each `N`. -/
theorem block_power_zero_one {σ : ℕ → ℕ} (inj : ∀ i j, σ i = σ j → i = j) {time : ℕ → ℕ}
    (wander : ∀ N i, i < N → N ≤ power σ (time N) i) (st : Z ≤ pullback (reindex σ) Z)
    (less : Deficient (blockLaw t k) Z) : Null (blockLaw t k) Z :=
  (blockCode t k).isProper.zero_one (a := fun _ : Unit => reindex (stretch k σ))
    (b := fun _ => reindex σ) (fun _ => reindex_stretch hk t)
    (fun _ st => power_zero_one (stretch_injective hk inj) (time := time)
      (fun N p hp => by
        rw [power_stretch hk]
        exact stretch_wanders hk (wander N) p hp) (st ())) (fun _ => st) less

/-- **The two-sided shift of biased coins is ergodic for arbitrary regions, without choice.** -/
theorem block_two_sided_zero_one {z : ℤ} (nz : z ≠ 0) (st : Z ≤ pullback (reindex (slide z)) Z)
    (less : Deficient (blockLaw t k) Z) : Null (blockLaw t k) Z :=
  block_power_zero_one hk t (slide_injective z) (time := fun N => N) (slide_wanders nz) st less

/-- **The one-sided shift of biased coins is ergodic for arbitrary regions, without choice.** -/
theorem block_shift_zero_one {j : ℕ} (hj : 0 < j) (st : Z ≤ pullback (reindex (· + j)) Z)
    (less : Deficient (blockLaw t k) Z) : Null (blockLaw t k) Z := by
  have p (n : ℕ) : ∀ i, power (· + j) n i = i + n * j := by
    induction n with
    | zero => exact fun i => by rw [Nat.zero_mul]; rfl
    | succ n ih => exact fun i => by rw [power, ih, Nat.succ_mul]; omega
  refine block_power_zero_one hk t (fun _ _ h => Nat.add_right_cancel h) (time := fun N => N)
    (fun N i _ => ?_) st less
  rw [p]
  exact Nat.le_trans (Nat.le_mul_of_pos_right N hj) (Nat.le_add_left _ _)

/-- **The law of Hewitt and Savage for biased coins, without choice.** A sublocale that is stable
under exchanging neighbouring coins and has less than full measure is null. -/
theorem block_exchangeable_zero_one (st : Stable swaps Z) (less : Deficient (blockLaw t k) Z) :
    Null (blockLaw t k) Z :=
  block_wandering_zero_one hk t farCycle_injective farCycle_wanders (le_pullback_farCycle st) less

end LowerValuation

/-! ### The new coins are independent and biased -/

/-- How many blocks give heads. -/
def heads (t : List Bool → Bool) (k : ℕ) : ℤ := total k fun v => ind (t v)

/-- How many blocks give the coin `b`. -/
def weight (t : List Bool → Bool) (k : ℕ) (b : Bool) : ℤ := cond b (heads t k) (2 ^ k - heads t k)

/-- How many words of old coins give the new word `w`. -/
def chances (t : List Bool → Bool) (k : ℕ) (w : List Bool) : ℤ :=
  total (k * w.length) fun v => ind (decide ((blockCode t k).out w.length v = w))

theorem chances_nil (t : List Bool → Bool) (k : ℕ) : chances t k [] = 1 := rfl

/-- **The new coins are independent.** The next coin is `b` with chance `weight t k b / 2 ^ k`,
whatever the coins before it are. -/
theorem chances_snoc (t : List Bool → Bool) (k : ℕ) (w : List Bool) (b : Bool) :
    chances t k (w ++ [b]) = chances t k w * weight t k b := by
  have l : (w ++ [b]).length = w.length + 1 := List.length_append
  have last : total k (fun y => ind (decide (t y = b))) = weight t k b := by
    cases b with
    | true => exact total_congr fun y _ => by cases t y <;> rfl
    | false =>
      have k' := total_add k (fun y => ind (decide (t y = false))) fun y => ind (t y)
      rw [total_congr (g := fun _ => 1) fun y _ => by cases t y <;> rfl, total_const,
        Int.one_mul] at k'
      change _ = 2 ^ k - total k _
      omega
  rw [chances, l, Nat.mul_succ, total_append, ← last, chances, Int.mul_comm, ← total_mul]
  refine total_congr fun x hx => ?_
  rw [Int.mul_comm, ← total_mul]
  refine total_congr fun y hy => ?_
  have e : (blockCode t k).out (w.length + 1) (x ++ y) =
      (blockCode t k).out w.length x ++ [t y] := by
    rw [Code.out, Code.out_append fun i hi => by
      rw [hx]; exact Nat.mul_le_mul_left k (Nat.succ_le_of_lt hi)]
    change _ ++ [t (((x ++ y).drop (k * w.length)).take k)] = _
    rw [List.drop_left' hx, List.take_of_length_le (Nat.le_of_eq hy)]
  rw [e]
  rcases Decidable.em ((blockCode t k).out w.length x = w) with h | h
  · rw [h, decide_eq_true rfl]
    change _ = 1 * _
    rw [Int.one_mul]
    congr 1
    exact decide_eq_decide.mpr ⟨fun h => (List.cons.inj (List.append_cancel_left h)).1,
      fun h => by rw [h]⟩
  · rw [decide_eq_false h, decide_eq_false fun h' => h
      (List.append_inj h' (Code.length_out _ x)).1]
    exact (Int.zero_mul _).symm

/-- The fair law of an open that is decided by the first `T` coins. -/
theorem fair_lt_of_decided {V : CoinOpen} {T : ℕ} {f : List Bool → Bool}
    (hf : ∀ v : List Bool, T ≤ v.length → (V.mem v ↔ f (v.take T) = true)) {n : ℕ} {q : ℤ} :
    (fair V).lt n q ↔ q * 2 ^ T < total T (fun v => ind (f v)) * 2 ^ n := by
  constructor
  · rintro ⟨r, c, h, l⟩
    have k := (l.refine V.extends_mem T).le_total (f := fun v => ind (f (v.take T)))
      (fun _ _ => ind_nonneg _) fun v hv h => by
        rw [(hf v (by omega)).mp h]
        exact Int.le_refl _
    have e : total (n + r + T) (fun v => ind (f (v.take T))) =
        total T (fun v => ind (f v)) * 2 ^ (n + r) := by
      rw [Nat.add_comm, total_append, Int.mul_comm, ← total_mul]
      exact total_congr fun x hx => by
        rw [total_congr (g := fun _ => ind (f x)) fun y _ => by rw [List.take_left' hx],
          total_const, Int.mul_comm]
    rw [e] at k
    refine Int.lt_of_mul_lt_mul_right ?_ (Int.le_of_lt (two_pow_pos r))
    have h := Int.mul_lt_mul_of_pos_right h (two_pow_pos T)
    refine Int.lt_of_lt_of_le (Int.lt_of_le_of_lt (Int.le_of_eq ?_) h)
      (Int.le_trans k (Int.le_of_eq ?_)) <;> ring
  · intro h
    refine ⟨T, _, h, ?_⟩
    rw [Nat.add_comm]
    refine Many.refine V.extends_mem (many_total fun v hv => ?_) n
    have k := hf v (Nat.le_of_eq hv.symm)
    rw [List.take_of_length_le (Nat.le_of_eq hv)] at k
    cases h : f v with
    | false => exact .inl (Int.le_refl _)
    | true => exact .inr ⟨Int.le_refl _, k.mpr h⟩

/-- **The chance that the new coins begin with `w`** is `chances t k w / 2 ^ (k * w.length)`. By
`chances_snoc` this is the product of the chances of its letters. -/
theorem blockLaw_cylinder (t : List Bool → Bool) (k : ℕ) (w : List Bool) {n : ℕ} {q : ℤ} :
    (blockLaw t k (cylinder w)).lt n q ↔ q * 2 ^ (k * w.length) < chances t k w * 2 ^ n := by
  have fit : (blockCode t k).Enough w.length (k * w.length) := fun i hi =>
    Nat.mul_le_mul_left k (Nat.succ_le_of_lt hi)
  refine fair_lt_of_decided (V := (blockCode t k).inverse (cylinder w)) fun v hv => ?_
  rw [decide_eq_true_iff, Code.out_of_le fit hv]
  constructor
  · rintro ⟨m, h⟩
    let u := List.replicate ((blockCode t k).need m) true
    obtain ⟨_, ⟨s, hs⟩, _⟩ := h u (Code.enough_later v (Nat.le_of_eq List.length_replicate.symm))
    have le : w.length ≤ m := by
      rw [← Code.length_out (c := blockCode t k) m (v ++ u), ← hs, List.length_append]
      exact Nat.le_add_right _ _
    have e := Code.out_take (c := blockCode t k) le (v ++ u)
    rw [← hs, List.take_left] at e
    rw [← Code.out_append (fit.mono (Nat.le_refl _) hv) u]
    exact e.symm
  · intro h
    exact Code.mem_inverse (m := w.length) (fit.mono (Nat.le_refl _) hv)
      (by rw [h]; exact ⟨trivial, List.prefix_refl w, trivial⟩)

/-! ### Every dyadic bias occurs -/

/-- The number written by a word. -/
def number : List Bool → ℕ
  | [] => 0
  | b :: v => cond b (2 ^ v.length) 0 + number v

/-- Heads if the number of the block is below `a`. -/
def belowTest (a : ℕ) (v : List Bool) : Bool := decide (number v < a)

theorem total_number (k : ℕ) : ∀ a : ℕ,
    total k (fun v => ind (belowTest a v)) = ((min a (2 ^ k) : ℕ) : ℤ) := by
  induction k with
  | zero =>
    intro a
    cases a with
    | zero => rfl
    | succ a =>
      rw [Nat.pow_zero, Nat.min_eq_right (Nat.succ_le_succ (Nat.zero_le a))]
      exact congrArg ind (decide_eq_true (Nat.succ_pos a))
  | succ k ih =>
    intro a
    have e : total k (fun v => ind (belowTest a (true :: v))) =
        total k fun v => ind (belowTest (a - 2 ^ k) v) := total_congr fun v hv => by
      refine congrArg ind (decide_eq_decide.mpr ?_)
      change 2 ^ v.length + number v < a ↔ _
      rw [hv]
      constructor <;> intro h <;> omega
    have f : total k (fun v => ind (belowTest a (false :: v))) =
        total k fun v => ind (belowTest a v) := total_congr fun v _ => by
      refine congrArg ind (decide_eq_decide.mpr ?_)
      change 0 + number v < a ↔ _
      rw [Nat.zero_add]
    rw [total, f, e, ih, ih, ← Int.natCast_add, Nat.pow_succ]
    congr 1
    omega

/-- **Each fraction `a / 2 ^ k` is the chance of heads for some test.** -/
theorem heads_below {a k : ℕ} (h : a ≤ 2 ^ k) : heads (belowTest a) k = a := by
  rw [heads, total_number, Nat.min_eq_left h]

end Constructive
