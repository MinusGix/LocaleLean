/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.Horizontal
import LocaleLean.LowerReals.Indicator

/-! # The integral of a nonnegative extended lower-real function

Only the measures of threshold opens enter the definition. All the results
here allow infinite mass and use no points of the domain.
-/

namespace LocaleLean.Integration
open SigmaCompleteLattice LowerFunction Horizontal
open scoped ENNReal
universe u v
noncomputable section
variable {X : Type u} {Y : Type v} [SigmaFrame X] [SigmaFrame Y]

/-- Horizontal integration by lower sums of rational strips. -/
def layerIntegral (μ : SigmaValuation X) (f : LowerFunction X) : ℝ≥0∞ :=
  area fun q => μ (f.above q)

theorem layerIntegral_mono (μ : SigmaValuation X) : Monotone (layerIntegral μ) :=
  fun _ _ h => area_mono fun q => μ.mono (h q)

/-- A rational step on an arbitrary open, including one with infinite measure. -/
theorem layerIntegral_step (μ : SigmaValuation X) (c : ℚ) (U : X) :
    layerIntegral μ (step c U) = ENNReal.ofReal (c : ℝ) * μ U := by
  apply area_rectangle
  intro q hq
  rw [step_above, ite_eq_right (not_lt.mpr hq)]
  split <;> simp

@[simp] theorem layerIntegral_indicator (μ : SigmaValuation X) (U : X) :
    layerIntegral μ (indicator U) = μ U := by
  simp [indicator, layerIntegral_step]

@[simp] theorem layerIntegral_ofRat (μ : SigmaValuation X) (c : ℚ) :
    layerIntegral μ (ofRat c) = ENNReal.ofReal (c : ℝ) * μ ⊤ :=
  layerIntegral_step μ c ⊤

@[simp] theorem layerIntegral_bot (μ : SigmaValuation X) :
    layerIntegral μ ⊥ = 0 := by
  change layerIntegral μ (ofRat 0) = 0
  simp

/-- Transport only needs preservation of the measures of opens. -/
theorem layerIntegral_pullback (μ : SigmaValuation X) (ν : SigmaValuation Y) (h : X →σ Y)
    (hm : ∀ a, ν (h a) = μ a) (f : LowerFunction X) :
    layerIntegral ν (f.pullback h) = layerIntegral μ f := by
  simp only [layerIntegral, pullback_above, hm]

/-- Monotone convergence on an arbitrary σ-frame. -/
theorem layerIntegral_supSeq (μ : SigmaValuation X) {f : ℕ → LowerFunction X}
    (hf : Monotone f) : layerIntegral μ (supSeq f) = ⨆ n, layerIntegral μ (f n) := by
  have hc (q : ℚ) : μ ((supSeq f).above q) = ⨆ n, μ ((f n).above q) :=
    μ.σcontinuous (f := fun n => (f n).above q) fun _ _ h => hf h q
  simp only [layerIntegral, hc]
  exact area_iSup (f := fun n q => μ ((f n).above q)) fun _ _ h q => μ.mono (hf h q)

private theorem width_anti (μ : SigmaValuation X) (f : LowerFunction X) (U : X) :
    Antitone (fun q => μ (U ⊓ f.above q)) :=
  fun _ _ h => μ.mono (inf_le_inf_left _ (f.antitone h))

/-- Integrating over variable regions gives a σ-valuation. -/
def layerValuation (μ : SigmaValuation X) (f : LowerFunction X) : SigmaValuation X where
  toFun U := layerIntegral (μ.restrict U) f
  map_bot' := by
    simp only [layerIntegral, SigmaValuation.restrict_apply, bot_inf_eq, μ.map_bot]
    have h : area (fun _ => 0) = ENNReal.ofReal ((0 : ℚ) : ℝ) * 0 :=
      area_rectangle (fun _ _ => by simp)
    simpa using h
  monotone' := fun _ _ h => area_mono fun _ => μ.mono (inf_le_inf_right _ h)
  modular' U V := by
    simp only [layerIntegral, SigmaValuation.restrict_apply]
    rw [← area_add (width_anti μ f U) (width_anti μ f V),
      ← area_add (width_anti μ f (U ⊔ V)) (width_anti μ f (U ⊓ V))]
    congr 1
    funext q
    simpa only [SigmaValuation.restrict_apply, inf_comm (f.above q)] using
      (μ.restrict (f.above q)).modular U V
  σcontinuous' U hU := by
    have hc (q : ℚ) : μ (σSup U ⊓ f.above q) = ⨆ n, μ (U n ⊓ f.above q) := by
      simpa only [SigmaValuation.restrict_apply, inf_comm (f.above q)] using
        (μ.restrict (f.above q)).σcontinuous hU
    simp only [layerIntegral, SigmaValuation.restrict_apply, hc]
    exact area_iSup (f := fun n q => μ (U n ⊓ f.above q))
      fun _ _ h _ => μ.mono (inf_le_inf_right _ (hU h))

@[simp] theorem layerValuation_apply (μ : SigmaValuation X) (f : LowerFunction X) (U : X) :
    layerValuation μ f U = layerIntegral (μ.restrict U) f := rfl

@[simp] theorem layerValuation_top (μ : SigmaValuation X) (f : LowerFunction X) :
    layerValuation μ f ⊤ = layerIntegral μ f := by
  simp [layerIntegral]

@[simp] theorem layerValuation_indicator (μ : SigmaValuation X) (U : X) :
    layerValuation μ (indicator U) = μ.restrict U := by
  ext
  simp [inf_comm]

end
end LocaleLean.Integration
