/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.LowerReals
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith

/-! # Indicators of arbitrary opens, rational constants and infinity -/

namespace LocaleLean.LowerFunction
open SigmaCompleteLattice
noncomputable section
universe u v
variable {X : Type u} {Y : Type v} [SigmaFrame X] [SigmaFrame Y]

/-- A step of height c on U and zero elsewhere. A negative height is clipped at zero. -/
def step (c : ℚ) (U : X) : LowerFunction X where
  above q := if q < 0 then ⊤ else if q < c then U else ⊥
  negative q hq := by rw [ite_eq_left hq]
  rounded q := by
    apply le_antisymm
    · by_cases hq : q < 0
      · obtain ⟨r, hqr, hr⟩ := exists_between hq
        refine le_trans ?_ (le_higher _ hqr)
        simp [hr]
      · by_cases hc : q < c
        · obtain ⟨r, hqr, hr⟩ := exists_between hc
          refine le_trans ?_ (le_higher _ hqr)
          simp [hq, hc, hr, not_lt.mpr ((le_of_not_gt hq).trans hqr.le)]
        · simp [hq, hc]
    · apply higher_le
      intro r hqr
      split_ifs <;> first | exact le_rfl | exact le_top | exact bot_le | exfalso; linarith

/-- The indicator of an open requires no complement. -/
def indicator (U : X) : LowerFunction X := step 1 U

/-- The constant with value max(c, 0). -/
def ofRat (c : ℚ) : LowerFunction X := step c ⊤

instance : Bot (LowerFunction X) := ⟨ofRat 0⟩
instance : Top (LowerFunction X) := ⟨{
  above := fun _ => ⊤
  negative := fun _ _ => rfl
  rounded := fun q => top_le_iff.mp (le_higher (fun _ => ⊤) (lt_add_one q)) |>.symm
}⟩

theorem step_above (c : ℚ) (U : X) (q : ℚ) :
    (step c U).above q = if q < 0 then ⊤ else if q < c then U else ⊥ := rfl

theorem indicator_above (U : X) (q : ℚ) :
    (indicator U).above q = if q < 0 then ⊤ else if q < 1 then U else ⊥ := rfl

@[simp] theorem indicator_above_zero (U : X) : (indicator U).above 0 = U := by
  simp [indicator_above]

@[simp] theorem top_above (q : ℚ) : (⊤ : LowerFunction X).above q = ⊤ := rfl

theorem bot_above (q : ℚ) : (⊥ : LowerFunction X).above q = if q < 0 then ⊤ else ⊥ := by
  change (step 0 (⊤ : X)).above q = _
  rw [step_above]; split_ifs <;> rfl

instance : BoundedOrder (LowerFunction X) where
  le_top _ _ := le_top
  bot_le f q := by
    rw [bot_above]
    split
    · rename_i h; rw [f.negative q h]
    · exact bot_le

@[simp] theorem indicator_le_indicator_iff {U V : X} :
    indicator U ≤ indicator V ↔ U ≤ V := by
  constructor
  · intro h; simpa using h 0
  · intro h q
    simp only [indicator_above]
    split_ifs <;> first | exact h | exact le_rfl

@[simp] theorem pullback_indicator (h : X →σ Y) (U : X) :
    (indicator U).pullback h = indicator (h U) := by
  ext q
  simp only [pullback_above, indicator_above]
  split_ifs <;> simp

@[simp] theorem indicator_supSeq (U : ℕ → X) :
    indicator (σSup U) = supSeq (fun n => indicator (U n)) := by
  ext q
  simp only [supSeq_above, indicator_above]
  split_ifs <;> simp

end
end LocaleLean.LowerFunction
