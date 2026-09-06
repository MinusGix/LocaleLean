/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.Signed

/-! # Absolute-value estimates and domination

Absolute integrability is preserved by absolute value and by domination of
absolute values in the analytic order. The signed integral is bounded by the
integral of the absolute value, giving an estimate for differences as well.
-/

universe u
namespace LocaleLean.Integration
open Reals
variable {X : Type u} [SigmaFrame X]

namespace SimpleIntegrable

/-- The absolute value of an integrable simple function is integrable. -/
theorem abs {μ : SigmaValuation X} {f : C X} (hf : SimpleIntegrable μ f) :
    SimpleIntegrable μ (C.abs f) :=
  (hf.isSimple.isNonnegSimple_abs.integrable_iff μ).mpr hf.abs_finite

/-- A simple function dominated in absolute value by an integrable one is integrable. -/
theorem of_abs_le {μ : SigmaValuation X} {f g : C X} (hf : IsSimple f)
    (hg : SimpleIntegrable μ g) (h : C.AnLE' (C.abs f) (C.abs g)) :
    SimpleIntegrable μ f :=
  ⟨hf, ne_top_of_le_ne_top hg.abs_finite
    (simpleIntegral_mono μ hf.isNonnegSimple_abs hg.isSimple.isNonnegSimple_abs h)⟩

/-- Domination by an integrable upper bound suffices for a nonnegative simple function. -/
theorem of_nonneg_le {μ : SigmaValuation X} {f g : C X} (hf : IsNonnegSimple f)
    (hg : SimpleIntegrable μ g) (h : C.AnLE' f g) : SimpleIntegrable μ f := by
  apply of_abs_le hf.isSimple hg
  rw [hf.abs_eq]
  exact h.trans (C.AnLE'_self_abs g)

end SimpleIntegrable

/-- The absolute value of a signed integral is bounded by the integral of absolute value. -/
theorem abs_signedSimpleIntegral_le (μ : SigmaValuation X) {f : C X}
    (hf : SimpleIntegrable μ f) :
    |signedSimpleIntegral μ f hf| ≤
      (simpleIntegral μ (C.abs f) hf.isSimple.isNonnegSimple_abs).toReal := by
  have hu := signedSimpleIntegral_mono μ hf hf.abs (C.AnLE'_self_abs f)
  have hl := signedSimpleIntegral_mono μ hf.neg hf.abs (C.AnLE'_neg_abs f)
  rw [signedSimpleIntegral_eq_nonneg μ hf.abs hf.isSimple.isNonnegSimple_abs] at hu hl
  rw [signedSimpleIntegral_neg μ hf] at hl
  exact abs_le.mpr ⟨by linarith, hu⟩

/-- An integrable absolute-value majorant bounds the signed integral of a simple function. -/
theorem abs_signedSimpleIntegral_le_of_abs_le (μ : SigmaValuation X) {f g : C X}
    (hf : IsSimple f) (hg : SimpleIntegrable μ g) (h : C.AnLE' (C.abs f) (C.abs g)) :
    |signedSimpleIntegral μ f (SimpleIntegrable.of_abs_le hf hg h)| ≤
      (simpleIntegral μ (C.abs g) hg.isSimple.isNonnegSimple_abs).toReal := by
  have hi := SimpleIntegrable.of_abs_le hf hg h
  apply (abs_signedSimpleIntegral_le μ hi).trans
  have hm := signedSimpleIntegral_mono μ hi.abs hg.abs h
  simpa only [signedSimpleIntegral_eq_nonneg μ hi.abs hf.isNonnegSimple_abs,
    signedSimpleIntegral_eq_nonneg μ hg.abs hg.isSimple.isNonnegSimple_abs] using hm

/-- The difference of two integrals is controlled by the absolute-value integral
of the difference. -/
theorem abs_signedSimpleIntegral_sub_le (μ : SigmaValuation X) {f g : C X}
    (hf : SimpleIntegrable μ f) (hg : SimpleIntegrable μ g) :
    |signedSimpleIntegral μ f hf - signedSimpleIntegral μ g hg| ≤
      (simpleIntegral μ (C.abs (f - g)) (hf.sub hg).isSimple.isNonnegSimple_abs).toReal := by
  simpa only [signedSimpleIntegral_sub μ hf hg] using abs_signedSimpleIntegral_le μ (hf.sub hg)

end LocaleLean.Integration
