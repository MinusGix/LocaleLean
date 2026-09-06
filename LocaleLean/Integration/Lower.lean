/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.Order

/-! # The lower integral

Take the supremum of the integrals of nonnegative rational simple functions
below the integrand in analytic order. The value is in `ℝ≥0∞`, with no finiteness
assumption on the valuation or approximation assumption on the σ-frame.

The intended integrands are analytically nonnegative. The definition is total:
if the integrand is not nonnegative, there are no admissible simples and the
supremum is zero. This convention does not define a signed integral.
Agreement on simples does not assert that arbitrary functions have enough
simple approximants, nor does it imply additivity or monotone convergence.
-/

universe u
namespace LocaleLean.Integration
open Reals
open scoped ENNReal
variable {X : Type u} [SigmaFrame X]

/-- Supremum of nonnegative simple integrals below the integrand in analytic order. -/
noncomputable def lowerIntegral (μ : SigmaValuation X) (f : C X) : ℝ≥0∞ :=
  ⨆ (s : C X) (hs : IsNonnegSimple s) (_ : C.AnLE' s f), simpleIntegral μ s hs

/-- Every admissible simple integral is a lower bound for the lower integral. -/
theorem simpleIntegral_le_lowerIntegral (μ : SigmaValuation X) {s f : C X}
    (hs : IsNonnegSimple s) (h : C.AnLE' s f) :
    simpleIntegral μ s hs ≤ lowerIntegral μ f :=
  le_iSup_of_le s (le_iSup_of_le hs (le_iSup_of_le h le_rfl))

/-- To bound the lower integral, it suffices to bound every admissible simple integral. -/
theorem lowerIntegral_le (μ : SigmaValuation X) {f : C X} {a : ℝ≥0∞}
    (h : ∀ s : C X, ∀ hs : IsNonnegSimple s, C.AnLE' s f → simpleIntegral μ s hs ≤ a) :
    lowerIntegral μ f ≤ a :=
  iSup_le fun s => iSup_le fun hs => iSup_le fun hsf => h s hs hsf

theorem lowerIntegral_le_iff (μ : SigmaValuation X) (f : C X) (a : ℝ≥0∞) :
    lowerIntegral μ f ≤ a ↔
      ∀ s : C X, ∀ hs : IsNonnegSimple s, C.AnLE' s f → simpleIntegral μ s hs ≤ a :=
  ⟨fun h _ hs hsf => (simpleIntegral_le_lowerIntegral μ hs hsf).trans h, lowerIntegral_le μ⟩

/-- A strict lower bound is witnessed by one admissible simple function. -/
theorem lt_lowerIntegral_iff (μ : SigmaValuation X) (f : C X) (a : ℝ≥0∞) :
    a < lowerIntegral μ f ↔
      ∃ (s : C X) (hs : IsNonnegSimple s), C.AnLE' s f ∧ a < simpleIntegral μ s hs := by
  simp only [lowerIntegral, lt_iSup_iff, exists_prop]

/-- Positivity of the lower integral has a nonnegative simple witness. -/
theorem lowerIntegral_pos_iff (μ : SigmaValuation X) (f : C X) :
    0 < lowerIntegral μ f ↔
      ∃ (s : C X) (hs : IsNonnegSimple s), C.AnLE' s f ∧ 0 < simpleIntegral μ s hs :=
  lt_lowerIntegral_iff μ f 0

/-- Enlarging the integrand enlarges its family of admissible simples. -/
theorem lowerIntegral_mono (μ : SigmaValuation X) {f g : C X} (h : C.AnLE' f g) :
    lowerIntegral μ f ≤ lowerIntegral μ g := by
  apply lowerIntegral_le
  intro s hs hsf
  exact simpleIntegral_le_lowerIntegral μ hs (hsf.trans h)

/-- The supremum construction extends the existing nonnegative simple integral exactly. -/
theorem lowerIntegral_eq_simpleIntegral (μ : SigmaValuation X) {f : C X}
    (hf : IsNonnegSimple f) : lowerIntegral μ f = simpleIntegral μ f hf := by
  apply le_antisymm
  · exact lowerIntegral_le μ (fun _ hs h => simpleIntegral_mono μ hs hf h)
  · exact simpleIntegral_le_lowerIntegral μ hf (C.AnLE'.rfl f)

@[simp] theorem lowerIntegral_zero (μ : SigmaValuation X) : lowerIntegral μ 0 = 0 := by
  rw [lowerIntegral_eq_simpleIntegral μ IsNonnegSimple.zero, simpleIntegral_zero]

theorem lowerIntegral_nonneg (μ : SigmaValuation X) (f : C X) : 0 ≤ lowerIntegral μ f :=
  bot_le

/-- There is an admissible simple exactly when the integrand is analytically nonnegative. -/
theorem exists_nonnegSimple_below_iff (f : C X) :
    (∃ s : C X, IsNonnegSimple s ∧ C.AnLE' s f) ↔ C.AnLE' 0 f := by
  constructor
  · rintro ⟨s, hs, h⟩
    exact ((isNonnegSimple_iff s).mp hs).2.trans h
  · intro h
    exact ⟨0, IsNonnegSimple.zero, h⟩

/-- Outside the nonnegative domain the admissible family is empty. -/
theorem lowerIntegral_eq_zero_of_not_nonneg (μ : SigmaValuation X) {f : C X}
    (h : ¬ C.AnLE' 0 f) : lowerIntegral μ f = 0 := by
  apply le_antisymm
  · exact lowerIntegral_le μ (fun s hs hsf =>
      (h ((exists_nonnegSimple_below_iff f).mp ⟨s, hs, hsf⟩)).elim)
  · exact bot_le

theorem lowerIntegral_eq_zero_of_nonpos (μ : SigmaValuation X) {f : C X}
    (h : C.AnLE' f 0) : lowerIntegral μ f = 0 := by
  apply le_antisymm
  · simpa only [lowerIntegral_zero] using lowerIntegral_mono μ h
  · exact bot_le

/-- The indicator formula includes clopens of infinite measure. -/
@[simp] theorem lowerIntegral_char (μ : SigmaValuation X) (S : Clopen X) :
    lowerIntegral μ S.χ = μ S.elt := by
  rw [lowerIntegral_eq_simpleIntegral μ (IsNonnegSimple.char S), simpleIntegral_char]

@[simp] theorem lowerIntegral_ofRat (μ : SigmaValuation X) {q : ℚ} (hq : 0 ≤ q) :
    lowerIntegral μ (C.ofReal (q : ℝ)) = ENNReal.ofReal (q : ℝ) * μ ⊤ := by
  rw [lowerIntegral_eq_simpleIntegral μ (IsNonnegSimple.ofRat hq), simpleIntegral_ofRat μ hq]

/-- Any nonnegative simple majorant bounds the lower integral. -/
theorem lowerIntegral_le_simpleIntegral (μ : SigmaValuation X) {f g : C X}
    (hg : IsNonnegSimple g) (h : C.AnLE' f g) :
    lowerIntegral μ f ≤ simpleIntegral μ g hg := by
  rw [← lowerIntegral_eq_simpleIntegral μ hg]
  exact lowerIntegral_mono μ h

end LocaleLean.Integration
