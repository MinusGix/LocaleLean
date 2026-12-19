/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.Layer
import LocaleLean.LowerReals.Spatial
import LocaleLean.CantorSpace
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-! # Horizontal integration agrees with the Lebesgue integral

At each point the finite horizontal sums form a directed family of measurable
staircases. Their supremum reconstructs the value of the lower cut. Integrating
each staircase recovers the corresponding sum of measured widths.
-/

namespace LocaleLean.Integration
open MeasureTheory TopologicalSpace Horizontal
open scoped ENNReal
noncomputable section
variable {α : Type*} [TopologicalSpace α]

namespace Staircase
variable (f : LowerFunction (Opens α))

private def test (q : ℚ) : α → ℝ≥0∞ :=
  (f.above q : Set α).indicator (fun _ => 1)

private theorem anti (x : α) : Antitone (fun q => test f q x) := by
  intro q r h
  by_cases hr : x ∈ f.above r
  · simp [test, hr, f.antitone h hr]
  · simp [test, hr]

private theorem recover (x : α) : area (fun q => test f q x) = f.evaluate x := by
  apply le_antisymm
  · by_contra! h
    obtain ⟨c, hc, hlo, hhi⟩ := ENNReal.lt_iff_exists_rat_btwn.mp h
    apply (not_le.mpr hhi)
    let w : ℚ → ℝ≥0∞ := fun q => if q < c then 1 else 0
    have hw : area w = ENNReal.ofReal (c : ℝ) * 1 := area_rectangle (fun _ _ => rfl)
    rw [mul_one] at hw
    refine le_trans ?_ hw.le
    apply area_mono
    intro q
    by_cases hq : q < c
    · simp [test, w, hq, Set.indicator]
      split <;> simp
    have hx : x ∉ f.above q :=
      fun hx => hlo.not_ge ((f.mem_above_iff x hc).mp (f.antitone (le_of_not_gt hq) hx)).le
    simp [test, w, hq, hx]
  · apply iSup_le
    intro q
    apply iSup_le
    intro hx
    by_cases hq : 0 ≤ q
    · refine le_iSup_of_le (⟨[q], by simp [hq]⟩ : Levels) ?_
      simp [strips, test, hx]
    · rw [ENNReal.ofReal_of_nonpos (by exact_mod_cast le_of_not_ge hq)]
      exact bot_le

variable [MeasurableSpace α] [BorelSpace α]

private theorem measurable_test (q : ℚ) : Measurable (test f q) :=
  measurable_const.indicator (f.above q).isOpen.measurableSet

private theorem measurable (a : ℚ) (l : List ℚ) :
    Measurable (fun x => strips (fun q => test f q x) a l) := by
  induction l generalizing a with
  | nil => exact measurable_const
  | cons b l ih => exact (measurable_const.mul (measurable_test f b)).add (ih b)

private theorem integrate (μ : Measure α) (a : ℚ) (l : List ℚ) :
    (∫⁻ x, strips (fun q => test f q x) a l ∂μ) =
      strips (fun q => μ (f.above q : Set α)) a l := by
  induction l generalizing a with
  | nil => simp [strips]
  | cons b l ih =>
    simp only [strips]
    rw [lintegral_add_right _ (measurable f b l),
      lintegral_const_mul _ (measurable_test f b), ih, test,
      lintegral_indicator_const (f.above b).isOpen.measurableSet, one_mul]

end Staircase
open Staircase

/-- Agreement with mathlib for every Borel measure, allowing infinite values and mass. -/
theorem layerIntegral_eq_lintegral [MeasurableSpace α] [BorelSpace α] (μ : Measure α)
    (f : LowerFunction (Opens α)) :
    layerIntegral (SigmaValuation.ofMeasure μ) f = ∫⁻ x, f.evaluate x ∂μ := by
  let g (l : Levels) (x : α) := strips (fun q => test f q x) 0 l.val
  have hd : Directed (· ≤ ·) g := by
    intro l m
    obtain ⟨k, hl, hm⟩ := Horizontal.common l m
    exact ⟨k, fun x => strips_refine (anti f x) hl k.property,
      fun x => strips_refine (anti f x) hm k.property⟩
  have he (x : α) : f.evaluate x = ⨆ l, g l x := (recover f x).symm
  simp_rw [he]
  rw [lintegral_iSup_directed_of_measurable (f := g) (fun l => Staircase.measurable f 0 l.val) hd]
  exact iSup_congr fun l => (integrate f μ 0 l.val).symm

end
end LocaleLean.Integration
