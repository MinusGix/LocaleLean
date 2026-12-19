/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.LayerComparison
import LocaleLean.Integration.Triangle
import LocaleLean.Integration.Evaluation
import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.Topology.Connected.Clopen

/-! # A strict comparison on the unit interval

Clopen rational simple functions on a connected space are constant. For
the coordinate function on the unit interval the clopen lower integral
is therefore zero. Horizontal integration gives the usual area of 1/2.
-/

namespace LocaleLean.Integration
open MeasureTheory Reals TopologicalSpace
open scoped ENNReal
noncomputable section

/-- On a preconnected space clopen simple functions cannot distinguish points. -/
theorem IsSimple.evaluate_eq {α : Type*} [TopologicalSpace α] [PreconnectedSpace α]
    {f : C (Opens α)} (hf : IsSimple f) (x y : α) :
    C.evaluate f x = C.evaluate f y := by
  classical
  obtain ⟨s, rfl⟩ := hf
  induction s with
  | nil => simp
  | cons a s ih =>
    obtain ⟨q, S⟩ := a
    have hc : (S.elt : Set α)ᶜ = (S.compl : Set α) := by
      ext z
      constructor
      · intro hz
        have ht : z ∈ S.elt ⊔ S.compl := by rw [S.isCompl'.sup_eq_top]; trivial
        exact ht.resolve_left hz
      · intro hz h
        have hd : z ∈ S.elt ⊓ S.compl := ⟨h, hz⟩
        rw [S.isCompl'.inf_eq_bot] at hd
        exact hd
    have hs : IsClopen (S.elt : Set α) :=
      ⟨isOpen_compl_iff.mp (hc.symm ▸ S.compl.isOpen), S.elt.isOpen⟩
    have he : x ∈ S.elt ↔ y ∈ S.elt := by
      change x ∈ (S.elt : Set α) ↔ y ∈ (S.elt : Set α)
      rcases isClopen_iff.mp hs with h | h <;> simp [h]
    simp only [SimpleRep.eval_cons, C.evaluate_add, C.evaluate_smul,
      Clopen.evaluate_char, he, ih]

namespace IntervalExample

/-- The identity coordinate on [0,1] as an ordinary pointfree real function. -/
def coordinate : NonnegFunction (Opens unitInterval) where
  toC := C.ofContinuous (fun x : unitInterval => (x : ℝ)) continuous_subtype_val
  nonneg := by
    apply (C.anLE'_iff_evaluate_le _ _).mpr
    intro x
    rw [C.evaluate_zero, C.evaluate_ofContinuous]
    exact x.property.1

/-- Length on the unit interval. -/
def length : SigmaValuation (Opens unitInterval) := SigmaValuation.ofMeasure volume

theorem clopen_integral : nonnegIntegral length coordinate = 0 := by
  apply le_antisymm _ bot_le
  apply lowerIntegral_le
  intro s hs h
  have he : s = 0 := by
    apply C.evaluate_ext
    intro x
    apply le_antisymm
    · rw [hs.isSimple.evaluate_eq x 0, C.evaluate_zero]
      have hz := (C.anLE'_iff_evaluate_le _ _).mp h 0
      simpa [coordinate] using hz
    · exact (C.anLE'_iff_evaluate_le _ _).mp ((isNonnegSimple_iff _).mp hs).2 x
  subst s
  exact (simpleIntegral_zero length).le

theorem width (q : ℚ) (hq : 0 ≤ q) :
    length (coordinate.toLower.above q) = ENNReal.ofReal (1 - (q : ℝ)) := by
  change volume (coordinate.toLower.above q : Set unitInterval) = _
  rw [unitInterval.volume_apply]
  have he : Subtype.val '' (coordinate.toLower.above q : Set unitInterval) =
      Set.Ioc (q : ℝ) 1 := by
    ext y
    have ht (x : unitInterval) : x ∈ coordinate.toLower.above q ↔ (q : ℝ) < x :=
      C.mem_ofContinuous_upperRay (fun x : unitInterval => (x : ℝ)) continuous_subtype_val x q
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨(ht x).mp hx, x.property.2⟩
    · rintro ⟨h, hy⟩
      have hq' : (0 : ℝ) ≤ q := by exact_mod_cast hq
      exact ⟨⟨y, hq'.trans h.le, hy⟩, (ht _).mpr h, rfl⟩
  rw [he, Real.volume_Ioc]

theorem horizontal_integral :
    layerIntegral length coordinate.toLower = ENNReal.ofReal (1 / 2) :=
  Horizontal.area_triangle width

theorem strict_gap :
    nonnegIntegral length coordinate < layerIntegral length coordinate.toLower := by
  rw [clopen_integral, horizontal_integral]
  exact ENNReal.ofReal_pos.mpr (by norm_num)

end IntervalExample
end
end LocaleLean.Integration
