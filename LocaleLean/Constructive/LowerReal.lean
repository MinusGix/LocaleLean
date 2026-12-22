/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import Mathlib.Order.Basic
import Mathlib.Tactic.Ring

/-! # Lower reals

A lower real is a number known by the fractions below it. It is given here by
the statements `k / 2 ^ n < x` for integers `k`. Only nonnegative values are
used, and infinity is allowed.

Dyadic fractions are used instead of rational numbers because Mathlib's order
and addition on `ℚ` depend on `Classical.choice`, while integer arithmetic does
not. Order, addition and cancellation of a bounded summand are proved without
choice. The statement `x ≤ k / 2 ^ n` is the negation `¬ x.lt n k`.
-/

namespace Constructive

/-- A nonnegative number given by the dyadic fractions below it. -/
@[ext] structure LowerReal where
  /-- The statement `k / 2 ^ n < x`. -/
  lt : ℕ → ℤ → Prop
  down {n : ℕ} {k j : ℤ} : lt n k → j ≤ k → lt n j
  scale {n : ℕ} {k : ℤ} : lt n k ↔ lt (n + 1) (2 * k)
  round {n : ℕ} {k : ℤ} : lt n k → ∃ m, lt (n + m) (k * 2 ^ m + 1)
  neg (n : ℕ) : lt n (-1)

theorem two_pow_pos (m : ℕ) : (0 : ℤ) < 2 ^ m := Int.pow_pos (by decide)

theorem mul_two_pow_le {j k : ℤ} (h : j ≤ k) (m : ℕ) : j * 2 ^ m ≤ k * 2 ^ m :=
  Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt (two_pow_pos m))

theorem le_of_mul_two_pow_le {j k : ℤ} {m : ℕ} (h : j * 2 ^ m ≤ k * 2 ^ m) : j ≤ k :=
  Int.le_of_mul_le_mul_right h (two_pow_pos m)

theorem mul_two_pow_add (k : ℤ) (m n : ℕ) : k * 2 ^ (m + n) = k * 2 ^ m * 2 ^ n := by ring

namespace LowerReal

theorem recast {x : LowerReal} {n m : ℕ} {k j : ℤ} (h : x.lt n k) (e : n = m) (f : k = j) :
    x.lt m j := by
  subst e f
  exact h

theorem lift (x : LowerReal) (n m : ℕ) (k : ℤ) : x.lt n k ↔ x.lt (n + m) (k * 2 ^ m) := by
  induction m with
  | zero => exact ⟨fun h => recast h rfl (by ring), fun h => recast h rfl (by ring)⟩
  | succ m ih =>
    rw [ih, x.scale]
    exact ⟨fun h => recast h rfl (by ring), fun h => recast h rfl (by ring)⟩

instance : PartialOrder LowerReal where
  le x y := ∀ n k, x.lt n k → y.lt n k
  le_refl _ _ _ h := h
  le_trans _ _ _ f g n k h := g n k (f n k h)
  le_antisymm _ _ f g := LowerReal.ext <| funext fun n => funext fun k =>
    propext ⟨f n k, g n k⟩

/-- Addition: a fraction is below `x + y` if it is at most the sum of a fraction
below `x` and one below `y`. -/
instance : Add LowerReal where
  add x y :=
    { lt n k := ∃ m a b, x.lt (n + m) a ∧ y.lt (n + m) b ∧ k * 2 ^ m ≤ a + b
      down := by
        rintro n k j ⟨m, a, b, ha, hb, h⟩ hj
        exact ⟨m, a, b, ha, hb, (mul_two_pow_le hj m).trans h⟩
      scale := by
        intro n k
        constructor
        · rintro ⟨m, a, b, ha, hb, h⟩
          refine ⟨m, 2 * a, 2 * b, recast (x.scale.mp ha) (by omega) rfl,
            recast (y.scale.mp hb) (by omega) rfl, ?_⟩
          rw [Int.mul_assoc]
          omega
        · rintro ⟨m, a, b, ha, hb, h⟩
          refine ⟨m + 1, a, b, recast ha (by omega) rfl, recast hb (by omega) rfl, ?_⟩
          rwa [show k * 2 ^ (m + 1) = 2 * k * 2 ^ m by ring]
      round := by
        rintro n k ⟨m, a, b, ha, hb, h⟩
        obtain ⟨r, hr⟩ := x.round ha
        refine ⟨m + r, 0, _, _, recast hr (by omega) rfl,
          recast ((y.lift _ r _).mp hb) (by omega) rfl, ?_⟩
        have k1 := mul_two_pow_le h r
        rw [Int.add_mul] at k1
        rw [mul_two_pow_add]
        omega
      neg n := ⟨1, -1, -1, x.neg _, y.neg _, by decide⟩ }

theorem add_lt {x y : LowerReal} {n : ℕ} {k : ℤ} : (x + y).lt n k ↔
    ∃ m a b, x.lt (n + m) a ∧ y.lt (n + m) b ∧ k * 2 ^ m ≤ a + b := Iff.rfl

theorem add_comm_le (x y : LowerReal) : x + y ≤ y + x := by
  rintro n k ⟨m, a, b, ha, hb, h⟩
  exact ⟨m, b, a, hb, ha, by omega⟩

protected theorem add_comm (x y : LowerReal) : x + y = y + x :=
  le_antisymm (add_comm_le x y) (add_comm_le y x)

protected theorem add_mono {x x' y y' : LowerReal} (h : x ≤ x') (k : y ≤ y') :
    x + y ≤ x' + y' := by
  rintro n j ⟨m, a, b, ha, hb, e⟩
  exact ⟨m, a, b, h _ _ ha, k _ _ hb, e⟩

/-- Some whole number is not below `x`. -/
def Bounded (x : LowerReal) : Prop := ∃ B : ℤ, ¬ x.lt 0 B

theorem Bounded.mono {x y : LowerReal} (h : Bounded y) (le : x ≤ y) : Bounded x :=
  h.imp fun _ hB k => hB (le _ _ k)

/-- **A bounded summand can be cancelled.** A fraction below `x` that is not
yet found below `y` forces ever larger fractions below `z`. -/
theorem le_of_add_le_add {x y z : LowerReal} (fin : Bounded z) (h : x + z ≤ y + z) : x ≤ y := by
  intro n k hk
  obtain ⟨m, hm⟩ := x.round hk
  obtain ⟨B, hB⟩ := fin
  have grow (j : ℕ) : y.lt n k ∨ z.lt (n + m) (j - 1) := by
    induction j with
    | zero => exact Or.inr (recast (z.neg _) rfl (by omega))
    | succ j ih =>
      refine ih.elim Or.inl fun hz => ?_
      obtain ⟨r, a, b, ha, hb, e⟩ := h (n + m) (k * 2 ^ m + 1 + (j - 1))
        ⟨0, _, _, hm, hz, by rw [Int.pow_zero, Int.mul_one]⟩
      rcases Int.le_total (k * 2 ^ (m + r)) a with le | le
      · exact Or.inl ((y.lift n (m + r) k).mpr (recast (y.down ha le) (by omega) rfl))
      · refine Or.inr ((z.lift _ r _).mpr (z.down hb ?_))
        rw [mul_two_pow_add] at le
        rw [show (k * 2 ^ m + 1 + ((j : ℤ) - 1)) = k * 2 ^ m + j by omega, Int.add_mul] at e
        rw [show (((j + 1 : ℕ) : ℤ) - 1) = j by omega]
        omega
  refine (grow ((B * 2 ^ (n + m)).toNat + 1)).resolve_right fun hz => hB ?_
  refine (z.lift 0 (n + m) B).mpr (recast (z.down hz ?_) (by omega) rfl)
  have := Int.self_le_toNat (B * 2 ^ (n + m))
  omega

theorem le_of_add_le_add_left {x y z : LowerReal} (fin : Bounded z) (h : z + x ≤ z + y) :
    x ≤ y := by
  rw [LowerReal.add_comm z x, LowerReal.add_comm z y] at h
  exact le_of_add_le_add fin h

/-- An upper bound at one level is an upper bound at every level. -/
theorem not_lt_lift {x : LowerReal} {n m : ℕ} {k j : ℤ} (h : ¬ x.lt n k)
    (le : k * 2 ^ m ≤ j) : ¬ x.lt (n + m) j :=
  fun hj => h ((x.lift n m k).mpr (x.down hj le))

end LowerReal
end Constructive
