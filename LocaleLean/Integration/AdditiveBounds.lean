/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.AbsorptionLogic
import LocaleLean.Integration.FiniteIncrement

/-! # The addition table with probabilities distinguished

Mark which laws are probabilities. Rational upper bounds for the
evaluation of any law, including an infinite one, have finite
certificates in the addition table and the zero set of the test.
-/

open scoped ENNReal
open SigmaValuation SigmaCompleteLattice NullMixtures
noncomputable section

namespace NullMixtures
variable {D : Type*} (add : D → D → D) (P Z : Set D)

/-- Add n copies of p to r. No zero constant is needed. -/
def repeatAdd (p : D) : ℕ → D → D
  | 0, r => r
  | n+1, r => add p (repeatAdd p n r)

/-- The comparison of n copies of p with m copies of a unit law,
allowing a remainder on the right that vanishes at the chosen test. -/
def bound (p : D) (m n : ℕ) :=
  p ∈ Z ∨ ∃ q ∈ P, ∃ z ∈ Z, ∃ r, repeatAdd add p n r = repeatAdd add q m z

def price (p : D) : ℝ≥0∞ :=
  ⨅ m : ℕ, ⨅ n : ℕ, ⨅ _ : n ≠ 0, ⨅ _ : bound add P Z p m n, (m : ℝ≥0∞) / n

theorem rational_between {a b : ℝ≥0∞} (k : a < b) :
    ∃ m n : ℕ, n ≠ 0 ∧ a < (m : ℝ≥0∞) / n ∧ (m : ℝ≥0∞) / n < b := by
  obtain ⟨q,pos,l,r⟩ := ENNReal.lt_iff_exists_rat_btwn.mp k
  have eq : ENNReal.ofReal (q : ℝ) = (q.num.toNat : ℝ≥0∞) / q.den := by
    rw [Rat.cast_def,ENNReal.ofReal_div_of_pos (by exact_mod_cast q.den_pos),
      ENNReal.ofReal_natCast,← ENNReal.ofReal_natCast q.num.toNat,
      ← Int.cast_natCast,Int.toNat_of_nonneg (Rat.num_nonneg.mpr pos)]
  exact ⟨_,q.den,q.den_pos.ne',l.trans_eq eq,eq.symm.trans_lt r⟩

end NullMixtures

namespace SigmaValuation
variable {L : Type*} [SigmaCompleteLattice L]
variable {X : Type*} [SigmaFrame X]

def units (L : Type*) [SigmaCompleteLattice L] :=
  {p : SigmaValuation L | p.IsProbabilityValuation}

def atZero (x : L) := {p : SigmaValuation L | p x = 0}

theorem repeatAdd_apply (p : SigmaValuation L) (n : ℕ) (r : SigmaValuation L) (x : L) :
    repeatAdd plus p n r x = n * p x + r x := by
  induction n with
  | zero => simp [repeatAdd]
  | succ n h =>
    rw [repeatAdd,plus_apply,h,Nat.cast_succ,add_mul,one_mul,add_comm _ (p x),add_assoc]

theorem bound_le {x : L} {p : SigmaValuation L} {m n : ℕ}
    (k : bound plus (units L) (atZero x) p m n) : n * p x ≤ m := by
  rcases k with (z|⟨q,h,z,e,r,a⟩)
  · rw [show p x = 0 from z,mul_zero]
    exact zero_le
  have hq : q ⊤ = 1 := (show q.IsProbabilityValuation from h).measure_top
  have t := DFunLike.congr_fun a x
  rw [repeatAdd_apply,repeatAdd_apply,show z x = 0 from e,add_zero] at t
  exact le_self_add.trans (t.le.trans ((mul_le_mul_right ((q.mono le_top).trans_eq hq) _).trans_eq
    (mul_one _)))

theorem le_bound {p : SigmaValuation X} {x : X} {m n : ℕ} (hn : n ≠ 0)
    (l : n * p x ≤ m) : bound plus (units X) (atZero x) p m n := by
  by_cases zero : p x = 0
  · exact Or.inl zero
  have fin : p x ≠ ∞ := fun e => ENNReal.natCast_ne_top m
    (top_unique ((ENNReal.mul_eq_top.mpr (Or.inl ⟨Nat.cast_ne_zero.mpr hn,e⟩)).ge.trans l))
  let t := p.restrict x
  have := p.restrict_isFiniteValuation x fin
  have top : t ⊤ = p x := by simp [t]
  let q := t.normalize
  let z := p.increment x fin (sup_inf_left x)
  have z0 : z x = 0 := by change p (x ⊔ x) - p x = 0; simp
  refine Or.inr ⟨q,t.normalize_probability (top.trans_ne zero),z.times n,?_,
    q.times (m - n * p x),?_⟩
  · change (n : ℝ≥0∞) * z x = 0
    rw [z0,mul_zero]
  apply SigmaValuation.ext
  intro y
  have e : p x * q y = p (x ⊓ y) := by
    change p x * ((t ⊤)⁻¹ * t y) = _
    rw [top,← mul_assoc,ENNReal.mul_inv_cancel zero fin,one_mul]
    rfl
  have a : z y + p (x ⊓ y) = p y := p.increment_add x fin (sup_inf_left x) y
  rw [repeatAdd_apply,repeatAdd_apply,times_apply,times_apply,← a,mul_add,← e,
    add_assoc,← mul_assoc,← add_mul,add_tsub_cancel_of_le l,add_comm]

theorem bound_iff {x : X} {p : SigmaValuation X} {m n : ℕ} (hn : n ≠ 0) :
    bound plus (units X) (atZero x) p m n ↔ p x ≤ (m : ℝ≥0∞) / n := by
  rw [ENNReal.le_div_iff_mul_le (Or.inl (Nat.cast_ne_zero.mpr hn))
    (Or.inl (ENNReal.natCast_ne_top _)),mul_comm]
  exact ⟨bound_le,le_bound hn⟩

theorem price_atZero (x : X) (p : SigmaValuation X) :
    price plus (units X) (atZero x) p = p x := by
  apply le_antisymm
  · by_contra! k
    obtain ⟨m,n,h,l,r⟩ := rational_between k
    exact r.not_ge (iInf_le_of_le m (iInf_le_of_le n (iInf_le_of_le h
      (iInf_le_of_le ((bound_iff h).mpr l.le) le_rfl))))
  exact le_iInf fun _ => le_iInf fun _ => le_iInf fun h => le_iInf fun k =>
    (bound_iff h).mp k

/-- Numerical evaluation on the tests read directly from addition. -/
theorem price_fromAddition (x : X) (p : SigmaValuation X) :
    NullMixtures.price plus (units X) (vanishes (fromAddition X x)) p = p x := by
  rw [show vanishes (fromAddition X x) = atZero x from Set.ext (fromAddition_zero x)]
  exact price_atZero x p

end SigmaValuation
end
