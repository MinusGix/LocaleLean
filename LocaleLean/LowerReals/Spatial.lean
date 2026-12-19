/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.LowerReals.Indicator
import LocaleLean.Reals.Evaluation
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-! # On a topological space the tests describe lower semicontinuous functions

This comparison uses classical extended nonnegative real values. The pointfree
presentation and integral do not rely on a representation by points.
-/

namespace LocaleLean.LowerFunction
open TopologicalSpace SigmaCompleteLattice
open scoped ENNReal
noncomputable section
variable {α : Type*} [TopologicalSpace α]

/-- Read a cut at a point by taking the supremum of its witnessed lower bounds. -/
def evaluate (f : LowerFunction (Opens α)) (x : α) : ℝ≥0∞ :=
  ⨆ q : ℚ, ⨆ _ : x ∈ f.above q, ENNReal.ofReal (q : ℝ)

theorem lt_evaluate (f : LowerFunction (Opens α)) (x : α) (a : ℝ≥0∞) :
    a < f.evaluate x ↔ ∃ q : ℚ, x ∈ f.above q ∧ a < ENNReal.ofReal (q : ℝ) := by
  simp only [evaluate, lt_iSup_iff, exists_prop]

theorem lowerSemicontinuous_evaluate (f : LowerFunction (Opens α)) :
    LowerSemicontinuous f.evaluate := by
  apply lowerSemicontinuous_iff_isOpen_preimage.mpr
  intro a
  have e : f.evaluate ⁻¹' Set.Ioi a =
      ⋃ q : ℚ, ⋃ _ : a < ENNReal.ofReal (q : ℝ), (f.above q : Set α) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_Ioi, lt_evaluate, Set.mem_iUnion, exists_prop,
      SetLike.mem_coe, and_comm]
  rw [e]
  exact isOpen_iUnion fun q => isOpen_iUnion fun _ => (f.above q).isOpen

private theorem mem_higher (U : ℚ → Opens α) (x : α) (q : ℚ) :
    x ∈ higher U q ↔ ∃ r : ℚ, q < r ∧ x ∈ U r := by
  change Reals.C.opensPoint x (higher U q) ↔ _
  rw [map_higher, higher, Point.σiSup_prop_iff]
  apply exists_congr
  intro r
  by_cases h : q < r
  · rw [ite_eq_left h, and_iff_right h]; rfl
  · simp [h]

theorem mem_above_iff (f : LowerFunction (Opens α)) (x : α) {q : ℚ} (hq : 0 ≤ q) :
    x ∈ f.above q ↔ ENNReal.ofReal (q : ℝ) < f.evaluate x := by
  rw [lt_evaluate]
  constructor
  · rw [f.rounded q, mem_higher]
    rintro ⟨r, hqr, hx⟩
    refine ⟨r, hx, (ENNReal.ofReal_lt_ofReal_iff ?_).mpr (by exact_mod_cast hqr)⟩
    exact_mod_cast hq.trans_lt hqr
  · rintro ⟨r, hx, hr⟩
    have hqr : q < r := by
      by_contra! h
      exact hr.not_ge (ENNReal.ofReal_le_ofReal (by exact_mod_cast h))
    exact f.antitone hqr.le hx

/-- A lower semicontinuous function supplies all the required opens. -/
def ofLowerSemicontinuous (g : α → ℝ≥0∞) (hg : LowerSemicontinuous g) :
    LowerFunction (Opens α) where
  above q := if q < 0 then ⊤ else
    ⟨g ⁻¹' Set.Ioi (ENNReal.ofReal (q : ℝ)), hg.isOpen_preimage _⟩
  negative q hq := by rw [ite_eq_left hq]
  rounded q := by
    apply SetLike.ext
    intro x
    rw [mem_higher]
    by_cases hq : q < 0
    · obtain ⟨r, hqr, hr⟩ := exists_between hq
      rw [ite_eq_left hq]
      exact iff_of_true trivial ⟨r, hqr, by rw [ite_eq_left hr]; trivial⟩
    rw [ite_eq_right hq]
    change ENNReal.ofReal (q : ℝ) < g x ↔ _
    constructor
    · intro h
      obtain ⟨r, hr, hlo, hhi⟩ := ENNReal.lt_iff_exists_rat_btwn.mp h
      have hqr : q < r := by
        by_contra! hle
        exact hlo.not_ge (ENNReal.ofReal_le_ofReal (by exact_mod_cast hle))
      exact ⟨r, hqr, by rw [ite_eq_right (not_lt.mpr hr)]; exact hhi⟩
    · rintro ⟨r, hqr, hx⟩
      rw [ite_eq_right (not_lt.mpr ((le_of_not_gt hq).trans hqr.le))] at hx
      exact (ENNReal.ofReal_le_ofReal (show (q : ℝ) ≤ r by exact_mod_cast hqr.le)).trans_lt hx

/-- Spatial comparison, including the value +∞. -/
def equivLowerSemicontinuous :
    LowerFunction (Opens α) ≃ {g : α → ℝ≥0∞ // LowerSemicontinuous g} where
  toFun f := ⟨f.evaluate, f.lowerSemicontinuous_evaluate⟩
  invFun g := ofLowerSemicontinuous g.val g.property
  left_inv f := by
    apply LowerFunction.ext
    funext q
    by_cases h : q < 0
    · exact ((ofLowerSemicontinuous _ f.lowerSemicontinuous_evaluate).negative q h).trans
        (f.negative q h).symm
    apply SetLike.ext
    intro x
    rw [mem_above_iff f x (le_of_not_gt h)]
    simp only [ofLowerSemicontinuous, ite_eq_right h]
    rfl
  right_inv g := by
    apply Subtype.ext
    funext x
    let f := ofLowerSemicontinuous g.val g.property
    change f.evaluate x = g.val x
    have test (q : ℚ) (hq : 0 ≤ q) :
        ENNReal.ofReal (q : ℝ) < f.evaluate x ↔ ENNReal.ofReal (q : ℝ) < g.val x := by
      rw [← mem_above_iff f x hq]
      simp only [f, ofLowerSemicontinuous, ite_eq_right (not_lt.mpr hq)]
      rfl
    apply le_antisymm
    · by_contra! h
      obtain ⟨q, hq, hlo, hhi⟩ := ENNReal.lt_iff_exists_rat_btwn.mp h
      exact hlo.not_ge ((test q hq).mp hhi).le
    · by_contra! h
      obtain ⟨q, hq, hlo, hhi⟩ := ENNReal.lt_iff_exists_rat_btwn.mp h
      exact hlo.not_ge ((test q hq).mpr hhi).le

end
end LocaleLean.LowerFunction
