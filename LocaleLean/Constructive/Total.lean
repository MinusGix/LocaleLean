/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Constructive.Kolmogorov

/-! # Sums over words, and averages over blocks

`total n f` is the sum of `f` over the words of length `n`. The main result is `mixing`. Let `s` be
the indicator of a set of words that is unchanged when a later block of `n` coins is brought to the
front, for enough blocks. Then `s` is nearly independent of what the first `n` coins do.

By symmetry the first block behaves like the average over all blocks. The average over many blocks
is close to its mean by the usual computation of a variance (`total_blocks_sq`). Everything here is
finite, and the numbers are integers.
-/

namespace Constructive

/-! ### Sums over words -/

/-- The sum of `f` over the words of length `n`. -/
def total : ℕ → (List Bool → ℤ) → ℤ
  | 0, f => f []
  | n + 1, f => total n (fun v => f (false :: v)) + total n (fun v => f (true :: v))

theorem total_congr {n : ℕ} {f g : List Bool → ℤ} (h : ∀ v : List Bool, v.length = n → f v = g v) :
    total n f = total n g := by
  induction n generalizing f g with
  | zero => exact h _ rfl
  | succ n ih =>
    rw [total, total, ih fun v hv => h (false :: v) (congrArg Nat.succ hv),
      ih fun v hv => h (true :: v) (congrArg Nat.succ hv)]

theorem total_mono {n : ℕ} {f g : List Bool → ℤ} (h : ∀ v : List Bool, v.length = n → f v ≤ g v) :
    total n f ≤ total n g := by
  induction n generalizing f g with
  | zero => exact h _ rfl
  | succ n ih =>
    exact Int.add_le_add (ih fun v hv => h (false :: v) (congrArg Nat.succ hv))
      (ih fun v hv => h (true :: v) (congrArg Nat.succ hv))

theorem total_add (n : ℕ) (f g : List Bool → ℤ) :
    total n (fun v => f v + g v) = total n f + total n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih => rw [total, ih, ih, total, total]; omega

theorem total_mul (n : ℕ) (c : ℤ) (f : List Bool → ℤ) :
    total n (fun v => c * f v) = c * total n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => rw [total, ih, ih, total, Int.mul_add]

theorem total_const (n : ℕ) (c : ℤ) : total n (fun _ => c) = c * 2 ^ n := by
  induction n with
  | zero => rw [Int.pow_zero, Int.mul_one]; rfl
  | succ n ih => rw [total, ih]; ring

theorem total_append (n m : ℕ) (f : List Bool → ℤ) :
    total (n + m) f = total n fun w => total m fun v => f (w ++ v) := by
  induction n generalizing f with
  | zero => rw [Nat.zero_add]; rfl
  | succ n ih => rw [Nat.add_right_comm, total, ih, ih]; rfl

theorem total_nonneg {n : ℕ} {f : List Bool → ℤ} (h : ∀ v : List Bool, v.length = n → 0 ≤ f v) :
    0 ≤ total n f := by
  have k := total_mono (f := fun _ => 0) h
  rwa [total_const, Int.zero_mul] at k

theorem Many.le_total {A : List Bool → Prop} {n : ℕ} {c : ℤ} (h : Many A n c)
    {f : List Bool → ℤ} (h0 : ∀ v : List Bool, v.length = n → 0 ≤ f v)
    (h1 : ∀ v : List Bool, v.length = n → A v → 1 ≤ f v) : c ≤ total n f := by
  induction n generalizing A c f with
  | zero =>
    rcases h with h | ⟨h, hA⟩
    · exact Int.le_trans h (h0 _ rfl)
    · exact Int.le_trans h (h1 _ rfl hA)
  | succ n ih =>
    obtain ⟨i, j, e, hi, hj⟩ := h
    have a := ih hi (fun v hv => h0 (false :: v) (congrArg Nat.succ hv))
      fun v hv => h1 (false :: v) (congrArg Nat.succ hv)
    have b := ih hj (fun v hv => h0 (true :: v) (congrArg Nat.succ hv))
      fun v hv => h1 (true :: v) (congrArg Nat.succ hv)
    exact Int.le_trans e (Int.add_le_add a b)

theorem many_total {A : List Bool → Prop} {n : ℕ} {f : List Bool → ℤ}
    (h : ∀ v : List Bool, v.length = n → f v ≤ 0 ∨ f v ≤ 1 ∧ A v) : Many A n (total n f) := by
  induction n generalizing A f with
  | zero => exact h _ rfl
  | succ n ih =>
    exact ⟨_, _, Int.le_refl _, ih fun v hv => h _ (congrArg Nat.succ hv),
      ih fun v hv => h _ (congrArg Nat.succ hv)⟩

/-! ### Bringing a block to the front -/

/-- Apply a map to the word after its first letter. -/
def under (g : List Bool → List Bool) : List Bool → List Bool
  | [] => []
  | b :: w => b :: g w

/-- Exchange the first two letters. -/
def swap : List Bool → List Bool
  | a :: b :: w => b :: a :: w
  | w => w

/-- Bring the letter at place `p` to the front. -/
def front : ℕ → List Bool → List Bool
  | 0, w => w
  | p + 1, w => swap (under (front p) w)

/-- Bring the `n` letters from place `p` on to the front. -/
def block : ℕ → ℕ → List Bool → List Bool
  | 0, _, w => w
  | n + 1, p, w => under (block n p) (front p w)

theorem total_under {g : List Bool → List Bool} (h : ∀ n f, total n (fun v => f (g v)) = total n f)
    (n : ℕ) (f : List Bool → ℤ) : total n (fun v => f (under g v)) = total n f := by
  cases n with
  | zero => rfl
  | succ n =>
    change total n (fun v => f (false :: g v)) + total n (fun v => f (true :: g v)) = _
    rw [h n fun v => f (false :: v), h n fun v => f (true :: v)]
    rfl

theorem total_swap (n : ℕ) (f : List Bool → ℤ) : total n (fun v => f (swap v)) = total n f := by
  match n with
  | 0 => rfl
  | 1 => rfl
  | n + 2 => simp only [total, swap]; omega

theorem total_front (p : ℕ) : ∀ n f, total n (fun v => f (front p v)) = total n f := by
  induction p with
  | zero => exact fun _ _ => rfl
  | succ p ih => exact fun n f =>
      (total_under ih n fun v => f (swap v)).trans (total_swap n f)

theorem total_block (m p : ℕ) : ∀ n f, total n (fun v => f (block m p v)) = total n f := by
  induction m with
  | zero => exact fun _ _ => rfl
  | succ m ih => exact fun n f =>
      (total_front p n fun v => f (under (block m p) v)).trans (total_under ih n f)

theorem front_append (u : List Bool) (c : Bool) (r : List Bool) :
    front u.length (u ++ c :: r) = c :: (u ++ r) := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    change swap (a :: front u.length (u ++ c :: r)) = _
    rw [ih]
    rfl

theorem block_append (u w r : List Bool) :
    block w.length u.length (u ++ (w ++ r)) = w ++ (u ++ r) := by
  induction w with
  | nil => rfl
  | cons c w ih =>
    change under _ (front u.length (u ++ c :: (w ++ r))) = _
    rw [front_append]
    exact congrArg (c :: ·) ih

/-! ### Blocks of coins -/

/-- The sum of `y` over the first `K` blocks of length `n`. -/
def blocks (n : ℕ) (y : List Bool → ℤ) : ℕ → List Bool → ℤ
  | 0, _ => 0
  | K + 1, v => y (v.take n) + blocks n y K (v.drop n)

theorem take_drop_append {w v : List Bool} {n : ℕ} (h : w.length = n) :
    (w ++ v).take n = w ∧ (w ++ v).drop n = v := ⟨List.take_left' h, List.drop_left' h⟩

theorem blocks_append {n K : ℕ} {y : List Bool → ℤ} {w v : List Bool} (h : w.length = n) :
    blocks n y (K + 1) (w ++ v) = y w + blocks n y K v := by
  rw [blocks, (take_drop_append h).1, (take_drop_append h).2]

theorem total_blocks {n : ℕ} {y : List Bool → ℤ} (mean : total n y = 0) (K m : ℕ) :
    total (K * n + m) (blocks n y K) = 0 := by
  induction K with
  | zero => exact (total_const _ 0).trans (Int.zero_mul _)
  | succ K ih =>
    rw [show (K + 1) * n + m = n + (K * n + m) by ring, total_append,
      total_congr (g := fun w => 2 ^ (K * n + m) * y w), total_mul, mean, Int.mul_zero]
    intro w hw
    rw [total_congr fun v _ => blocks_append hw, total_add, total_const, ih]
    ring

/-- **The variance of the sum over blocks.** -/
theorem total_blocks_sq {n : ℕ} {y : List Bool → ℤ} {B : ℤ} (mean : total n y = 0)
    (sq : ∀ w : List Bool, w.length = n → y w * y w ≤ B) (K m : ℕ) :
    total (K * n + m) (fun v => blocks n y K v * blocks n y K v) ≤
      K * B * 2 ^ (K * n + m) := by
  induction K with
  | zero =>
    refine Int.le_of_eq ((total_const _ 0).trans ?_)
    rw [Int.natCast_zero]
    ring
  | succ K ih =>
    rw [show (K + 1) * n + m = n + (K * n + m) by ring, total_append]
    have each (w : List Bool) (hw : w.length = n) :
        total (K * n + m) (fun v => blocks n y (K + 1) (w ++ v) * blocks n y (K + 1) (w ++ v)) ≤
          B * 2 ^ (K * n + m) + K * B * 2 ^ (K * n + m) := by
      have e : total (K * n + m)
          (fun v => blocks n y (K + 1) (w ++ v) * blocks n y (K + 1) (w ++ v)) =
          y w * y w * 2 ^ (K * n + m) +
            total (K * n + m) (fun v => blocks n y K v * blocks n y K v) := by
        rw [total_congr (g := fun v => y w * y w + (2 * y w * blocks n y K v +
            blocks n y K v * blocks n y K v)) fun v _ => by rw [blocks_append hw]; ring,
          total_add, total_add, total_const, total_mul, total_blocks mean]
        ring
      rw [e]
      exact Int.add_le_add (Int.mul_le_mul_of_nonneg_right (sq w hw)
        (Int.le_of_lt (two_pow_pos _))) ih
    refine Int.le_trans (total_mono each) (Int.le_of_eq ?_)
    rw [total_const, Int.natCast_add, Int.pow_add 2 n]
    push_cast
    ring

theorem sq_nonneg' (a : ℤ) : 0 ≤ a * a := by
  rw [← Int.natAbs_mul_self]
  exact Int.natCast_nonneg _

/-- By symmetry, `s` meets each block in the same way. -/
theorem total_mul_blocks {n T M : ℕ} {s y : List Bool → ℤ} (hT : M ≤ T)
    (inv : ∀ p, p + n ≤ M → ∀ v : List Bool, v.length = T → s (block n p v) = s v) (K : ℕ) :
    ∀ p, p + K * n ≤ M → total T (fun v => s v * blocks n y K (v.drop p)) =
      K * total T fun v => s v * y (v.take n) := by
  induction K with
  | zero =>
    intro p _
    rw [Int.natCast_zero, Int.zero_mul]
    exact (total_congr fun v _ => Int.mul_zero _).trans
      ((total_const _ 0).trans (Int.zero_mul _))
  | succ K ih =>
    intro p hp
    rw [Nat.succ_mul] at hp
    have one : total T (fun v => s v * y ((v.drop p).take n)) =
        total T fun v => s v * y (v.take n) := by
      rw [← total_block n p T fun v => s v * y (v.take n)]
      refine total_congr fun v hv => ?_
      rw [inv p (by omega) v hv]
      congr 2
      have h1 : (v.take p).length = p := List.length_take_of_le (by omega)
      have h2 : ((v.drop p).take n).length = n :=
        List.length_take_of_le (by rw [List.length_drop]; omega)
      have k := block_append (v.take p) ((v.drop p).take n) ((v.drop p).drop n)
      rw [List.take_append_drop, List.take_append_drop, h1, h2] at k
      rw [k]
      exact (List.take_left' h2).symm
    rw [total_congr (g := fun v => s v * y ((v.drop p).take n) +
      s v * blocks n y K (v.drop (p + n))) fun v _ => by
        rw [blocks, List.drop_drop, Int.mul_add], total_add, one, ih _ (by omega),
        Int.natCast_add]
    push_cast
    ring

/-- **A set that treats many blocks alike is nearly independent of the first one.** The error
is `1 / t` if there are at least `t * t` blocks. Here `x` is the indicator of an event of the first
`n` coins, and `s` that of the set. -/
theorem mixing {n T t : ℕ} (ht : 0 < t) {s x : List Bool → ℤ} (hT : t * t * n ≤ T)
    (inv : ∀ p, p + n ≤ t * t * n → ∀ v : List Bool, v.length = T → s (block n p v) = s v)
    (hs : ∀ v : List Bool, v.length = T → s v = 0 ∨ s v = 1)
    (hx : ∀ w : List Bool, w.length = n → 0 ≤ x w ∧ x w ≤ 1) :
    t * (total T (fun v => s v * x (v.take n)) * 2 ^ T -
      total T (fun v => x (v.take n)) * total T s) ≤ 2 ^ T * 2 ^ T := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hT
  let a := total n x
  let y (w : List Bool) : ℤ := 2 ^ n * x w + -a
  have a0 : 0 ≤ a := total_nonneg fun w hw => (hx w hw).1
  have a1 : a ≤ 2 ^ n := by
    have := total_mono fun w hw => (hx w hw).2
    rwa [total_const, Int.one_mul] at this
  have mean : total n y = 0 := by
    change total n (fun w => 2 ^ n * x w + -a) = 0
    rw [total_add, total_mul, total_const]
    change 2 ^ n * a + -a * 2 ^ n = 0
    ring
  have sq (w : List Bool) (hw : w.length = n) : y w * y w ≤ 2 ^ n * 2 ^ n := by
    have p := two_pow_pos n
    have h1 := Int.mul_le_mul_of_nonneg_left (hx w hw).1 (Int.le_of_lt p)
    have h2 := Int.mul_le_mul_of_nonneg_left (hx w hw).2 (Int.le_of_lt p)
    rw [Int.mul_zero] at h1
    rw [Int.mul_one] at h2
    have l : 0 ≤ 2 ^ n - y w := by change 0 ≤ 2 ^ n - (2 ^ n * x w + -a); omega
    have r : 0 ≤ 2 ^ n + y w := by change 0 ≤ 2 ^ n + (2 ^ n * x w + -a); omega
    have k := Int.mul_nonneg l r
    rw [show (2 ^ n - y w) * (2 ^ n + y w) = 2 ^ n * 2 ^ n - y w * y w by ring] at k
    omega
  let T := t * t * n + m
  let G := blocks n y (t * t)
  let c : ℤ := t * 2 ^ n
  let X := total T fun v => s v * y (v.take n)
  have sym : total T (fun v => s v * G v) = (t * t : ℕ) * X :=
    total_mul_blocks hT inv (t * t) 0 (by omega)
  have var : total T (fun v => G v * G v) ≤ (t * t : ℕ) * (2 ^ n * 2 ^ n) * 2 ^ T :=
    total_blocks_sq mean sq (t * t) m
  have key : 2 * c * ((t * t : ℕ) * X) ≤ c * c * 2 ^ T + total T fun v => G v * G v := by
    rw [← sym, ← total_mul, ← total_const, ← total_add]
    refine total_mono fun v hv => ?_
    rcases hs v hv with h | h <;> rw [h]
    · have := sq_nonneg' c
      have := sq_nonneg' (G v)
      rw [Int.zero_mul, Int.mul_zero]
      omega
    · have := sq_nonneg' (c - G v)
      rw [show (c - G v) * (c - G v) = c * c + G v * G v - 2 * c * (1 * G v) by ring] at this
      omega
  have tpos : (0 : ℤ) < t := Int.natCast_pos.mpr ht
  have main : t * X ≤ 2 ^ n * 2 ^ T := by
    have q : (0 : ℤ) < 2 * (t * t * 2 ^ n) :=
      Int.mul_pos (by decide) (Int.mul_pos (Int.mul_pos tpos tpos) (two_pow_pos n))
    refine Int.le_of_mul_le_mul_left ?_ q
    rw [Int.natCast_mul] at key var
    calc 2 * ((t : ℤ) * t * 2 ^ n) * (t * X) = 2 * c * (t * t * X) := by
          change _ = 2 * ((t : ℤ) * 2 ^ n) * (t * t * X)
          ring
      _ ≤ c * c * 2 ^ T + t * t * (2 ^ n * 2 ^ n) * 2 ^ T :=
          Int.le_trans key (Int.add_le_add_left var _)
      _ = 2 * (t * t * 2 ^ n) * (2 ^ n * 2 ^ T) := by
          change (t : ℤ) * 2 ^ n * (t * 2 ^ n) * 2 ^ T + _ = _
          ring
  have e1 : X = 2 ^ n * total T (fun v => s v * x (v.take n)) + -a * total T s := by
    rw [← total_mul, ← total_mul, ← total_add]
    refine total_congr fun v _ => ?_
    change s v * (2 ^ n * x (v.take n) + -a) = _
    ring
  have e2 : total T (fun v => x (v.take n)) * 2 ^ n = a * 2 ^ T := by
    obtain ⟨r, hr⟩ : ∃ r, T = n + r := by
      refine Nat.exists_eq_add_of_le (Nat.le_trans ?_ hT)
      exact Nat.le_mul_of_pos_left n (Nat.mul_pos ht ht)
    rw [hr, total_append, total_congr (g := fun w => 2 ^ r * x w), total_mul, Int.pow_add]
    · change 2 ^ r * a * 2 ^ n = _
      ring
    · intro w hw
      rw [total_congr fun v _ => by rw [List.take_left' hw], total_const]
      ring
  refine Int.le_of_mul_le_mul_left ?_ (two_pow_pos n)
  change 2 ^ n * (t * (total T (fun v => s v * x (v.take n)) * 2 ^ T -
    total T (fun v => x (v.take n)) * total T s)) ≤ 2 ^ n * (2 ^ T * 2 ^ T)
  have main := Int.mul_le_mul_of_nonneg_right main (Int.le_of_lt (two_pow_pos T))
  calc _ = t * (2 ^ n * total T (fun v => s v * x (v.take n)) * 2 ^ T -
        total T (fun v => x (v.take n)) * 2 ^ n * total T s) := by ring
    _ = t * X * 2 ^ T := by rw [e1, e2]; ring
    _ ≤ 2 ^ n * 2 ^ T * 2 ^ T := main
    _ = _ := by ring

end Constructive
