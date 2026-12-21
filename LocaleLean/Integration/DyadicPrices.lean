/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.ProbabilityHalves

/-! # Numerical prices from finite fair-mixture certificates

For a proposed zero set Z, costs zero and one are available on Z and
on the entire set of laws respectively. A fair split averages two
bounds. A single chain of n successive splits suffices for error less
than 2^(-n), including at prices zero and one. Equivalently the price
is the largest [0,1]-valued midpoint-affine function vanishing on Z.
-/

open scoped ENNReal
open SigmaValuation SigmaCompleteLattice NullMixtures
noncomputable section

namespace NullMixtures
variable {D : Type*} {mix : D → D → D} {Z : Set D} {f g : D → ℝ} {p q : D}

/-- An upper bound requiring only a zero test or the universal unit bound. -/
def Initial (Z : Set D) (p : D) (t : ℝ) := (p ∈ Z ∧ t = 0) ∨ t = 1

/-- At each split it suffices to continue down one branch. -/
inductive Bound (mix : D → D → D) (Z : Set D) : ℕ → D → ℝ → Prop where
  | start {p t} : Initial Z p t → Bound mix Z 0 p t
  | step {n p q u v} : Initial Z p u → Bound mix Z n q v →
      Bound mix Z (n+1) (mix p q) ((u + v) / 2)

structure Score (mix : D → D → D) (Z : Set D) (f : D → ℝ) : Prop where
  range : ∀ p, 0 ≤ f p ∧ f p ≤ 1
  zero : ∀ p ∈ Z, f p = 0
  affine : ∀ p q, f (mix p q) = (f p + f q) / 2

theorem Score.initial (h : Score mix Z f) {t : ℝ} (k : Initial Z p t) : f p ≤ t := by
  rcases k with ⟨m,rfl⟩|rfl
  · exact (h.zero p m).le
  exact (h.range p).2

theorem Score.sound (h : Score mix Z f) {n : ℕ} {t : ℝ} (k : Bound mix Z n p t) : f p ≤ t := by
  induction k with
  | start b => exact h.initial b
  | step b _ ih =>
    rw [h.affine]
    exact div_le_div_of_nonneg_right (add_le_add (h.initial b) ih) (by norm_num)

def value (mix : D → D → D) (Z : Set D) (p : D) :=
  sInf {t | ∃ n, Bound mix Z n p t}

theorem Score.price_le (h : Score mix Z f) (p : D) : f p ≤ value mix Z p := by
  refine le_csInf ⟨1,0,Bound.start (.inr rfl)⟩ ?_
  rintro _ ⟨_,b⟩
  exact h.sound b

theorem Score.exact (h : Score mix Z f)
    (approx : ∀ p n, ∃ t, Bound mix Z n p t ∧ t < f p + (2⁻¹ : ℝ) ^ n) (p : D) :
    value mix Z p = f p := by
  refine le_antisymm (le_of_not_gt fun k => ?_) (h.price_le p)
  obtain ⟨n,e⟩ := exists_pow_lt_of_lt_one (sub_pos.mpr k) (by norm_num : (2⁻¹ : ℝ) < 1)
  obtain ⟨t,b,l⟩ := approx p n
  have m : value mix Z p ≤ t := by
    apply csInf_le _ (show ∃ i, Bound mix Z i p t from ⟨n,b⟩)
    exact ⟨f p,by rintro _ ⟨_,a⟩; exact h.sound a⟩
  linarith

end NullMixtures

namespace ProbabilityLaw
variable {L : Type*} [SigmaCompleteLattice L]
variable {p q : ProbabilityLaw L}

def realPrice (u : L) (p : ProbabilityLaw L) := (p u).toReal

theorem real_zero {u : L} : realPrice u p = 0 ↔ p ∈ zeroSet u := by
  unfold realPrice
  rw [ENNReal.toReal_eq_zero_iff]
  exact or_iff_left (p.val.measure_ne_top _)

theorem price_score (u : L) : Score mix (zeroSet u) (realPrice u) := by
  refine ⟨fun p => ⟨ENNReal.toReal_nonneg,?_⟩,fun _ => real_zero.mpr,fun p q => ?_⟩
  · exact (ENNReal.toReal_mono ENNReal.one_ne_top (p.bound u)).trans_eq ENNReal.toReal_one
  simp only [realPrice,mix_apply,ENNReal.toReal_mul,
    ENNReal.toReal_add (p.val.measure_ne_top _) (q.val.measure_ne_top _),ENNReal.toReal_inv,
    ENNReal.toReal_ofNat,div_eq_mul_inv]

variable {u : L} (d : Decisive u)
include d

theorem Decisive.approx (p : ProbabilityLaw L) (n : ℕ) :
    ∃ t, Bound mix (zeroSet u) n p t ∧ t < realPrice u p + (2⁻¹ : ℝ) ^ n := by
  induction n generalizing p with
  | zero =>
    by_cases z : p u = 0
    · refine ⟨0,.start (.inl ⟨z,rfl⟩),?_⟩
      rw [real_zero.mpr z,pow_zero]
      norm_num
    have k : 0 < realPrice u p := lt_of_le_of_ne ((price_score u).range p).1
      (Ne.symm fun e => z (real_zero.mp e))
    exact ⟨1,.start (.inr rfl),by rw [pow_zero]; linarith⟩
  | succ n ih =>
    obtain ⟨q,r,rfl,v⟩ := d p
    obtain ⟨t,b,l⟩ := ih r
    have j : Initial (zeroSet u) q (realPrice u q) := by
      rcases v with z|z
      · exact Or.inl ⟨z,real_zero.mpr z⟩
      exact Or.inr (by rw [realPrice,z,ENNReal.toReal_one])
    refine ⟨_,.step j b,?_⟩
    rw [(price_score u).affine,pow_succ]
    linarith

theorem Decisive.price (p : ProbabilityLaw L) :
    value mix (zeroSet u) p = realPrice u p := (price_score u).exact d.approx p

theorem Decisive.maximal :
    IsGreatest {f | Score mix (zeroSet u) f} (realPrice u) :=
  ⟨price_score u,fun _ h p => (Score.price_le h p).trans_eq (d.price p)⟩

end ProbabilityLaw
end
