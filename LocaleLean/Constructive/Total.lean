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

`many_mul_le` turns such near independence into a bound for the measure of an improved
neighbourhood. The zero-one laws for rearrangements and for rules that move coins far away both
use it.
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

/-- If the sum of `s * G` is large then `G` is often far from zero, which its variance forbids. -/
theorem le_of_variance {n T t : ℕ} (ht : 0 < t) {s G : List Bool → ℤ} {X : ℤ}
    (hs : ∀ v : List Bool, v.length = T → s v = 0 ∨ s v = 1)
    (sum : (t * t : ℕ) * X ≤ total T fun v => s v * G v)
    (var : total T (fun v => G v * G v) ≤ (t * t : ℕ) * (2 ^ n * 2 ^ n) * 2 ^ T) :
    t * X ≤ 2 ^ n * 2 ^ T := by
  let c : ℤ := t * 2 ^ n
  have tpos : (0 : ℤ) < t := Int.natCast_pos.mpr ht
  have cpos : 0 ≤ 2 * c :=
    Int.mul_nonneg (by decide) (Int.mul_nonneg (Int.le_of_lt tpos) (Int.le_of_lt (two_pow_pos n)))
  have key : 2 * c * ((t * t : ℕ) * X) ≤ c * c * 2 ^ T + total T fun v => G v * G v := by
    refine Int.le_trans (Int.mul_le_mul_of_nonneg_left sum cpos) ?_
    rw [← total_mul, ← total_const, ← total_add]
    refine total_mono fun v hv => ?_
    rcases hs v hv with h | h <;> rw [h]
    · have := sq_nonneg' c
      have := sq_nonneg' (G v)
      rw [Int.zero_mul, Int.mul_zero]
      omega
    · have := sq_nonneg' (c - G v)
      rw [show (c - G v) * (c - G v) = c * c + G v * G v - 2 * c * (1 * G v) by ring] at this
      omega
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

/-- An indicator with its mean subtracted. The factor `2 ^ n` keeps it an integer. -/
def centered (n : ℕ) (x : List Bool → ℤ) (w : List Bool) : ℤ := 2 ^ n * x w + -total n x

theorem total_centered (n : ℕ) (x : List Bool → ℤ) : total n (centered n x) = 0 := by
  change total n (fun w => 2 ^ n * x w + -total n x) = 0
  rw [total_add, total_mul, total_const]
  ring

theorem centered_sq {n : ℕ} {x : List Bool → ℤ}
    (hx : ∀ w : List Bool, w.length = n → 0 ≤ x w ∧ x w ≤ 1) (w : List Bool)
    (hw : w.length = n) : centered n x w * centered n x w ≤ 2 ^ n * 2 ^ n := by
  have a0 : 0 ≤ total n x := total_nonneg fun w hw => (hx w hw).1
  have a1 : total n x ≤ 2 ^ n := by
    have := total_mono fun w hw => (hx w hw).2
    rwa [total_const, Int.one_mul] at this
  have p := two_pow_pos n
  have h1 := Int.mul_le_mul_of_nonneg_left (hx w hw).1 (Int.le_of_lt p)
  have h2 := Int.mul_le_mul_of_nonneg_left (hx w hw).2 (Int.le_of_lt p)
  rw [Int.mul_zero] at h1
  rw [Int.mul_one] at h2
  have l : 0 ≤ 2 ^ n - centered n x w := by rw [centered]; omega
  have r : 0 ≤ 2 ^ n + centered n x w := by rw [centered]; omega
  have k := Int.mul_nonneg l r
  rw [show (2 ^ n - centered n x w) * (2 ^ n + centered n x w) =
    2 ^ n * 2 ^ n - centered n x w * centered n x w by ring] at k
  omega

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
  let y := centered n x
  let T := t * t * n + m
  let G := blocks n y (t * t)
  let X := total T fun v => s v * y (v.take n)
  have sym : total T (fun v => s v * G v) = (t * t : ℕ) * X :=
    total_mul_blocks hT inv (t * t) 0 (by omega)
  have var : total T (fun v => G v * G v) ≤ (t * t : ℕ) * (2 ^ n * 2 ^ n) * 2 ^ T :=
    total_blocks_sq (total_centered n x) (centered_sq hx) (t * t) m
  have main : t * X ≤ 2 ^ n * 2 ^ T := le_of_variance ht hs (Int.le_of_eq sym.symm) var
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

/-! ### Deciding finitely many words -/

theorem AtMost.mono {A : List Bool → Prop} {m : ℕ} {p q : ℤ} (h : AtMost A m p) (le : p ≤ q) :
    AtMost A m q := fun n c l =>
  Int.le_trans (h n c l) (Int.mul_le_mul_of_nonneg_right le (Int.le_of_lt (two_pow_pos n)))

-- The linter suggests `classical` here, which would use choice.
set_option linter.unusedDecidableInType false in
/-- Finitely many statements can be decided, up to a double negation. -/
theorem not_not_decides {α : Type*} [DecidableEq α] (P : α → Prop) (l : List α) :
    ¬ ¬ ∃ χ : α → Bool, ∀ a ∈ l, χ a = true ↔ P a := by
  induction l with
  | nil => exact fun no => no ⟨fun _ => true, fun _ h => absurd h List.not_mem_nil⟩
  | cons b l ih =>
    refine fun no => ih fun ⟨χ, h⟩ => ?_
    have key (c : Bool) (hc : c = true ↔ P b) : False := by
      refine no ⟨fun a => if a = b then c else χ a, fun a ha => ?_⟩
      rcases Decidable.em (a = b) with rfl | ne
      · change (if a = a then c else χ a) = true ↔ P a
        rwa [ite_eq_left rfl]
      · change (if a = b then c else χ a) = true ↔ P a
        rw [ite_eq_right ne]
        exact h a ((List.mem_cons.mp ha).resolve_left ne)
    exact key false ⟨fun h => absurd h Bool.false_ne_true, fun hb => (key true ⟨fun _ => hb,
      fun _ => rfl⟩).elim⟩

/-- `1` for true and `0` for false. -/
def ind (b : Bool) : ℤ := cond b 1 0

theorem ind_cases (b : Bool) : ind b = 0 ∨ ind b = 1 := by
  cases b
  exacts [.inl rfl, .inr rfl]

theorem ind_nonneg (b : Bool) : 0 ≤ ind b := by cases b <;> decide

theorem ind_mono {b c : Bool} (h : b = true → c = true) : ind b ≤ ind c := by
  cases b with
  | false => cases c <;> decide
  | true => rw [h rfl]

/-- The words of length at most `i`. -/
def shortWords : ℕ → List (List Bool)
  | 0 => words 0
  | i + 1 => words (i + 1) ++ shortWords i

theorem mem_shortWords {i : ℕ} {w : List Bool} (h : w.length ≤ i) : w ∈ shortWords i := by
  induction i with
  | zero => exact mem_words (Nat.le_zero.mp h)
  | succ i ih =>
    rcases Nat.lt_or_ge i w.length with lt | ge
    · exact List.mem_append.mpr (.inl (mem_words (Nat.le_antisymm h lt)))
    · exact List.mem_append.mpr (.inr (ih ge))

/-! ### Improving a neighbourhood -/

/-- The words of length `n` in `u` whose initial word is not in `u`. -/
def fresh (u : List Bool → Bool) : ℕ → List Bool → ℤ
  | 0, w => ind (u w)
  | n + 1, w => ind (u w) - ind (u (w.take n))

/-- If each word of `u` comes with a condition `c`, this bounds the indicator of the sequences that
satisfy the condition for one of their initial words. -/
def bound (u : List Bool → Bool) (c : ℕ → List Bool → Bool) : ℕ → List Bool → ℤ
  | 0, v => ind (c 0 v) * fresh u 0 (v.take 0)
  | n + 1, v => bound u c n v + ind (c (n + 1) v) * fresh u (n + 1) (v.take (n + 1))

theorem fresh_cases {u : List Bool → Bool} {i : ℕ}
    (mono : ∀ n w, n < i → w.length = n + 1 → u (w.take n) = true →
    u w = true) {n : ℕ} (hn : n ≤ i) {w : List Bool} (hw : w.length = n) :
    0 ≤ fresh u n w ∧ fresh u n w ≤ 1 := by
  cases n with
  | zero => rcases ind_cases (u w) with h | h <;> rw [fresh, h] <;> decide
  | succ n =>
    have h1 := ind_mono (mono n w hn hw)
    rw [fresh]
    rcases ind_cases (u w) with h | h <;> rcases ind_cases (u (w.take n)) with k | k <;>
      rw [h, k] at h1 ⊢ <;> (clear mono; constructor) <;> omega

section Bound
variable {u : List Bool → Bool} {c : ℕ → List Bool → Bool} {i T : ℕ}
  (mono : ∀ n w, n < i → w.length = n + 1 → u (w.take n) = true → u w = true) (hT : i ≤ T)
include mono hT

theorem bound_step {n : ℕ} (hn : n ≤ i) {v : List Bool} (hv : v.length = T) :
    0 ≤ ind (c n v) * fresh u n (v.take n) :=
  Int.mul_nonneg (ind_nonneg _) (fresh_cases mono hn (List.length_take_of_le (by omega))).1

theorem bound_nonneg {n : ℕ} (hn : n ≤ i) {v : List Bool} (hv : v.length = T) :
    0 ≤ bound u c n v := by
  induction n with
  | zero => exact bound_step mono hT hn hv
  | succ n ih => exact Int.add_nonneg (ih (by omega)) (bound_step mono hT hn hv)

theorem le_bound {v : List Bool} (hv : v.length = T)
    (down : ∀ n, n < i → c (n + 1) v = true → c n v = true) {m : ℕ} (hm : m ≤ i) : ∀ n, n ≤ m →
    u (v.take n) = true → c n v = true → 1 ≤ bound u c m v := by
  induction m with
  | zero =>
    intro n hn hu hs
    obtain rfl := Nat.le_zero.mp hn
    rw [bound, fresh, hu, hs]
    decide
  | succ m ih =>
    intro n hn hu hs
    have b0 := bound_nonneg (c := c) mono hT (by omega : m ≤ i) hv
    have s0 := bound_step (c := c) mono hT hm hv
    rw [bound]
    rcases Nat.lt_or_ge n (m + 1) with lt | ge
    · have := ih (by omega) n (by omega) hu hs
      omega
    · obtain rfl := Nat.le_antisymm hn ge
      cases k : u (v.take m) with
      | true =>
        have := ih (by omega) m (Nat.le_refl _) k (down m hm hs)
        omega
      | false =>
        have e : fresh u (m + 1) (v.take (m + 1)) = 1 := by
          rw [fresh, hu, List.take_take, Nat.min_eq_left (Nat.le_succ m), k]
          rfl
        rw [hs, e]
        change 1 ≤ _ + 1 * 1
        omega

omit hT in
/-- If each condition is nearly independent of the first coins, the errors add up to less than
`1 / 2 ^ r`. -/
theorem total_bound {r : ℕ} {α : ℤ} (indep : ∀ n, n ≤ i → ∀ x : List Bool → ℤ,
      (∀ w : List Bool, w.length = n → 0 ≤ x w ∧ x w ≤ 1) →
      2 ^ (n + 1 + r) * (total T (fun v => ind (c n v) * x (v.take n)) * 2 ^ T -
        total T (fun v => x (v.take n)) * α) ≤ 2 ^ T * 2 ^ T) {n : ℕ} (hn : n ≤ i) :
    2 ^ r * 2 ^ (n + 1) * (total T (bound u c n) * 2 ^ T -
      total T (fun v => ind (u (v.take n))) * α) ≤ (2 ^ (n + 1) - 1) * (2 ^ T * 2 ^ T) := by
  have piece {n : ℕ} (hn : n ≤ i) := indep n hn (fresh u n) fun w hw => fresh_cases mono hn hw
  induction n with
  | zero =>
    refine Int.le_trans (Int.le_of_eq ?_) (Int.le_trans (piece hn) (Int.le_of_eq ?_))
    · rw [Int.pow_add 2 (0 + 1) r, Int.mul_comm (2 ^ r)]
      rfl
    · change _ = (2 - 1) * (2 ^ T * 2 ^ T)
      ring
  | succ n ih =>
    have h1 := ih (by omega)
    have h2 := piece hn
    have e : total T (fun v => fresh u (n + 1) (v.take (n + 1))) =
        total T (fun v => ind (u (v.take (n + 1)))) - total T fun v => ind (u (v.take n)) := by
      have k := total_add T (fun v => fresh u (n + 1) (v.take (n + 1)))
        fun v => ind (u (v.take n))
      rw [total_congr (g := fun v => ind (u (v.take (n + 1)))) fun v _ => by
        rw [fresh, List.take_take, Nat.min_eq_left (Nat.le_succ n)]; ring] at k
      omega
    have b : total T (bound u c (n + 1)) = total T (bound u c n) +
        total T fun v => ind (c (n + 1) v) * fresh u (n + 1) (v.take (n + 1)) :=
      total_add _ _ _
    rw [e] at h2
    rw [b]
    have h1 := Int.mul_le_mul_of_nonneg_left h1 (by decide : (0 : ℤ) ≤ 2)
    refine Int.le_trans (Int.le_of_eq ?_) (Int.le_trans (Int.add_le_add h1 h2)
      (Int.le_of_eq ?_)) <;> ring

end Bound

/-- **Bounds multiply if the conditions are nearly independent of the words.** Each word of `U` of
length `n ≤ i` comes with the condition `c n`. The conditions get stronger with `n`, and `c n` holds
together with an event of the first `n` coins about as often as if the two were independent and
`c n` had measure `α / 2 ^ T`. -/
theorem many_mul_le {U : CoinOpen} {m n : ℕ} {p q : ℤ} (hU : AtMost U.mem m p) {r j : ℕ}
    (e : r + j = m + n) {i T : ℕ} (hi : i ≤ T) {c : ℕ → List Bool → Bool} {α : ℤ}
    (down : ∀ n v, n < i → v.length = T → c (n + 1) v = true → c n v = true)
    (α0 : 0 ≤ α) (hα : α * 2 ^ n ≤ q * 2 ^ T)
    (indep : ∀ n, n ≤ i → ∀ x : List Bool → ℤ,
      (∀ w : List Bool, w.length = n → 0 ≤ x w ∧ x w ≤ 1) →
      2 ^ (n + 1 + r) * (total T (fun v => ind (c n v) * x (v.take n)) * 2 ^ T -
        total T (fun v => x (v.take n)) * α) ≤ 2 ^ T * 2 ^ T)
    {E : List Bool → Prop} {k : ℤ} (h : Many E T k)
    (hE : ∀ v : List Bool, v.length = T → E v → ∃ n, n ≤ i ∧ U.mem (v.take n) ∧ c n v = true) :
    k * 2 ^ (m + n) ≤ (p * q + 2 ^ j) * 2 ^ T := by
  refine Decidable.byContradiction fun no => ?_
  refine not_not_decides U.mem (shortWords i) fun ⟨u, hu⟩ => no ?_
  clear no
  have mono (n : ℕ) (w : List Bool) (hn : n < i) (hw : w.length = n + 1)
      (k : u (w.take n) = true) : u w = true := by
    refine (hu w (mem_shortWords (by rw [hw]; exact hn))).mpr ?_
    have l := (hu _ (mem_shortWords (by rw [List.length_take]; omega))).mp k
    have l := U.append (w.drop n) l
    rwa [List.take_append_drop] at l
  have hc : k ≤ total T (bound u c i) := by
    refine h.le_total (fun v hv => bound_nonneg mono hi (Nat.le_refl i) hv) fun v hv hv' => ?_
    obtain ⟨n, hn, hUn, hcn⟩ := hE v hv hv'
    exact le_bound mono hi hv (fun n hn => down n v hn hv) (Nat.le_refl i) n hn
      ((hu _ (mem_shortWords (by rw [List.length_take]; omega))).mpr hUn) hcn
  let N : ℤ := 2 ^ T
  let β := total T fun v => ind (u (v.take i))
  have Npos : 0 < N := two_pow_pos T
  have hβ : β * 2 ^ m ≤ p * N := hU T β (many_total fun v hv => by
    cases k : u (v.take i) with
    | false => exact .inl (Int.le_refl _)
    | true =>
      have l := (hu _ (mem_shortWords (by rw [List.length_take]; omega))).mp k
      have l := U.append (v.drop i) l
      rw [List.take_append_drop] at l
      exact .inr ⟨Int.le_refl _, l⟩)
  have excess : 2 ^ r * (total T (bound u c i) * N - β * α) ≤ N * N := by
    have h := total_bound mono indep (Nat.le_refl i)
    refine Int.le_of_mul_le_mul_left ?_ (two_pow_pos (i + 1))
    refine Int.le_trans (Int.le_of_eq ?_) (Int.le_trans h ?_)
    · change _ = 2 ^ r * 2 ^ (i + 1) * (_ * N - β * α)
      ring
    · exact Int.mul_le_mul_of_nonneg_right (Int.sub_le_self _ (by decide))
        (Int.mul_nonneg (Int.le_of_lt Npos) (Int.le_of_lt Npos))
  have prod : β * α * 2 ^ (m + n) ≤ p * q * (N * N) := by
    have h1 := Int.mul_le_mul_of_nonneg_right hβ
      (Int.mul_nonneg α0 (Int.le_of_lt (two_pow_pos n)))
    have h2 := Int.mul_le_mul_of_nonneg_left hα
      (Int.mul_nonneg hU.nonneg (Int.le_of_lt Npos))
    calc β * α * 2 ^ (m + n) = β * 2 ^ m * (α * 2 ^ n) := by ring
      _ ≤ p * N * (α * 2 ^ n) := h1
      _ ≤ p * N * (q * N) := h2
      _ = p * q * (N * N) := by ring
  have h3 := Int.mul_le_mul_of_nonneg_left excess (Int.le_of_lt (two_pow_pos j))
  have h4 := Int.mul_le_mul_of_nonneg_right hc
    (Int.mul_nonneg (Int.le_of_lt (two_pow_pos (m + n))) (Int.le_of_lt Npos))
  refine Int.le_of_mul_le_mul_right ?_ Npos
  calc k * 2 ^ (m + n) * N = k * (2 ^ (m + n) * N) := by ring
    _ ≤ total T (bound u c i) * (2 ^ (m + n) * N) := h4
    _ = 2 ^ j * (2 ^ r * (total T (bound u c i) * N - β * α)) + β * α * 2 ^ (m + n) := by
        rw [← e]; ring
    _ ≤ 2 ^ j * (N * N) + p * q * (N * N) := Int.add_le_add h3 prod
    _ = (p * q + 2 ^ j) * N * N := by ring

end Constructive
