/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.DyadicPrices

/-! # Reading certainty and recognizing an evaluation

A probability is certain of an open iff no finite sequence of fair
splittings can produce a component vanishing on the open. A score
vanishing when the open is impossible and equal to one whenever it is
certain has to be the ordinary price.
-/

open scoped ENNReal
open SigmaValuation SigmaCompleteLattice NullMixtures
noncomputable section

namespace NullMixtures
variable {D E : Type*} {m : D → D → D} {n : E → E → E} {Z : Set D} {W : Set E}

/-- Some component in a finite binary splitting belongs to Z. -/
inductive HasComponent (m : D → D → D) (Z : Set D) : D → Prop where
  | here {p} : p ∈ Z → HasComponent m Z p
  | left {p q} : HasComponent m Z p → HasComponent m Z (m p q)
  | right {p q} : HasComponent m Z q → HasComponent m Z (m p q)

theorem HasComponent.map (f : D → E) (aff : ∀ p q, f (m p q) = n (f p) (f q))
    (sub : ∀ p ∈ Z, f p ∈ W) {p} (h : HasComponent m Z p) : HasComponent n W (f p) := by
  induction h with
  | here k => exact .here (sub _ k)
  | left _ ih => rw [aff]; exact .left ih
  | right _ ih => rw [aff]; exact .right ih

theorem HasComponent.lt {f : D → ℝ} (s : Score m Z f) {p : D}
    (k : HasComponent m Z p) : f p < 1 := by
  induction k with
  | here h => rw [s.zero _ h]; norm_num
  | @left p q _ ih => rw [s.affine]; linarith [(s.range q).2]
  | @right p q _ ih => rw [s.affine]; linarith [(s.range p).2]

theorem Bound.component {i : ℕ} {p : D} {t : ℝ} (k : Bound m Z i p t) (l : t < 1) :
    HasComponent m Z p := by
  induction k with
  | start h => exact .here (h.resolve_right l.ne).1
  | step h _ ih =>
    rcases h with ⟨a,_⟩|rfl
    · exact .left (.here a)
    exact .right (ih (by linarith))

end NullMixtures

namespace ProbabilityLaw
variable {L : Type*} [SigmaCompleteLattice L]
variable {p q : ProbabilityLaw L}

variable {u : L} (d : Decisive u)
include d

theorem Decisive.component (p : ProbabilityLaw L) :
    HasComponent mix (zeroSet u) p ↔ realPrice u p < 1 := by
  refine ⟨fun h => h.lt (price_score u),fun l => ?_⟩
  obtain ⟨n,e⟩ := exists_pow_lt_of_lt_one (sub_pos.mpr l) (by norm_num : (2⁻¹ : ℝ) < 1)
  obtain ⟨t,b,k⟩ := d.approx p n
  exact b.component (by linarith)

theorem Decisive.certain (p : ProbabilityLaw L) :
    ¬ HasComponent mix (zeroSet u) p ↔ realPrice u p = 1 := by
  rw [d.component,not_lt]
  exact ⟨fun k => le_antisymm ((price_score u).range p).2 k,Eq.ge⟩

theorem Decisive.identify {f : ProbabilityLaw L → ℝ}
    (s : Score mix (zeroSet u) f) (one : ∀ p, realPrice u p = 1 → f p = 1) :
    f = realPrice u := by
  have step (p : ProbabilityLaw L) (n : ℕ) :
      realPrice u p ≤ f p + (2⁻¹ : ℝ) ^ n := by
    induction n generalizing p with
    | zero =>
      rw [pow_zero]
      exact ((price_score u).range p).2.trans (le_add_of_nonneg_left (s.range p).1)
    | succ n ih =>
      obtain ⟨q,r,rfl,v⟩ := d p
      have k : realPrice u q ≤ f q := by
        rcases v with z|z
        · rw [real_zero.mpr z]; exact (s.range q).1
        have e : realPrice u q = 1 := by rw [realPrice,z,ENNReal.toReal_one]
        exact e.le.trans (one q e).ge
      rw [s.affine,(price_score u).affine,pow_succ]
      linarith [ih r]
  funext p
  refine le_antisymm (d.maximal.2 s p) (le_of_not_gt fun l => ?_)
  obtain ⟨n,e⟩ := exists_pow_lt_of_lt_one (sub_pos.mpr l) (by norm_num : (2⁻¹ : ℝ) < 1)
  linarith [step p n]

end ProbabilityLaw
end
