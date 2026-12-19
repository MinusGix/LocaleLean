/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.Tonelli
import LocaleLean.Reals.Continuous

/-! # Evaluation of the inner integral at a point

When X has a point x, the section construction agrees with fixing x and
integrating the resulting function on Y. Y may still be pointless.
-/

open SigmaCompleteLattice SigmaFrame SigmaFrame.Tensor
open scoped ENNReal LocaleIntegral
noncomputable section
universe u
variable {X Y : Type u} [SigmaFrame X] [SigmaFrame Y]

namespace SigmaValuation

open Classical in
/-- The probability valuation concentrated at a σ-frame point. -/
def dirac (x : Point X) : SigmaValuation X where
  toFun a := if x a then 1 else 0
  map_bot' := by simp
  monotone' := by
    intro a b h
    by_cases ha : x a
    · simp [ha, show x b from x.monotone h ha]
    · simp [ha]
  modular' a b := by
    rw [x.map_sup, x.map_inf]
    by_cases ha : x a <;> by_cases hb : x b <;> simp [ha, hb]
  σcontinuous' f _ := by
    rw [x.map_σSup, Point.σSup_prop_iff]
    split
    next h =>
      obtain ⟨i, hi⟩ := h
      exact le_antisymm (le_iSup_of_le i (by simp [hi])) (iSup_le fun j => by split <;> simp)
    next h => simp [not_exists.mp h]

open Classical in
@[simp] theorem dirac_apply (x : Point X) (a : X) : dirac x a = if x a then 1 else 0 := rfl

instance (x : Point X) : IsProbabilityValuation (dirac x) := ⟨by simp⟩

end SigmaValuation

namespace LocaleLean.Integration
open LowerFunction SigmaValuation

/-- Dirac integration reads exactly the rational tests accepted by x. -/
theorem dirac_above_iff (x : Point X) (f : 𝓛₊ X) {q : ℚ} (hq : 0 ≤ q) :
    x (f.above q) ↔ ENNReal.ofReal (q : ℝ) < ∫ₗ f ∂(dirac x) := by
  constructor
  · intro h
    rw [f.rounded, map_higher, higher, Point.σiSup_prop_iff] at h
    obtain ⟨r, hr⟩ := h
    split at hr
    next e =>
      have low : step r (f.above r) ≤ f := by
        intro s
        rw [step_above]
        split
        next hs => rw [f.negative _ hs]
        split
        next hs => exact f.antitone hs.le
        · exact bot_le
      refine lt_of_lt_of_le ?_ (layerIntegral_mono (dirac x) low)
      rw [layerIntegral_step, dirac_apply, ite_eq_left hr, mul_one]
      exact (ENNReal.ofReal_lt_ofReal_iff (by exact_mod_cast hq.trans_lt e)).mpr
        (by exact_mod_cast e)
    · exact False.elim hr
  · contrapose!
    intro h
    have bound : (fun r => dirac x (f.above r)) ≤
        fun r => dirac x ((ofRat q : 𝓛₊ X).above r) := by
      intro r
      dsimp only
      rw [ofRat, step_above, dirac_apply, dirac_apply]
      by_cases hr : r < q
      · simp [hr]; split <;> simp
      · have hn : ¬ x (f.above r) := fun e => h (x.monotone (f.antitone (le_of_not_gt hr)) e)
        simp [hn]
    refine (Horizontal.area_mono bound).trans ?_
    change (∫ₗ (ofRat q : 𝓛₊ X) ∂(dirac x)) ≤ _
    rw [layerIntegral_ofRat, IsProbabilityValuation.measure_top, mul_one]

variable [DecidableEq X] [DecidableEq Y]

/-- Fix the first coordinate of a rectangle at the point x. -/
def slice (x : Point X) : X ⊗σ Y →σ Y :=
  lift ((Reals.propEmbed Y).comp x) SigmaFrameHom.id

open Classical in
theorem slice_tmul (x : Point X) (a : X) (b : Y) :
    slice x (tmul a b) = if x a then b else ⊥ := by
  rw [slice, lift_tmul]
  change Reals.propEmbed Y (x a) ⊓ b = _
  rw [Reals.propEmbed_apply]
  split <;> simp

theorem layerIntegral_dirac_inner (x : Point X) (ν : SigmaValuation Y)
    (f : 𝓛₊ (X ⊗σ Y)) :
    (∫ₗ innerIntegral ν f ∂(dirac x)) = ∫ₗ f.pullback (slice x) ∂ν := by
  classical
  have e : ν.map (slice x) = dirac x ⊗ᵥ ν := by
    apply prod_unique
    intro a b
    rw [map_apply, slice_tmul, dirac_apply]
    split <;> simp
  rw [layerIntegral_innerIntegral, ← e]
  rfl

theorem innerIntegral_above_iff (x : Point X) (ν : SigmaValuation Y)
    (f : 𝓛₊ (X ⊗σ Y)) {q : ℚ} (hq : 0 ≤ q) :
    x ((innerIntegral ν f).above q) ↔ ENNReal.ofReal (q : ℝ) < ∫ₗ f.pullback (slice x) ∂ν := by
  rw [dirac_above_iff x _ hq, layerIntegral_dirac_inner]

end LocaleLean.Integration
end
