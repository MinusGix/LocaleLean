/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.Estimates

/-! # Signed integration over opens

Restricting a valuation preserves absolute integrability. The signed restricted
integral accepts integrability on the region itself; global integrability is a
sufficient condition. For clopen regions, it agrees with integrating the function
multiplied by the indicator, with no global integrability requirement on the
original function.
-/

universe u
namespace LocaleLean.Integration
open Reals
variable {X : Type u} [SigmaFrame X]

namespace SimpleIntegrable

/-- An integrable simple function remains integrable after restricting the valuation. -/
theorem restrict {μ : SigmaValuation X} {f : C X} (hf : SimpleIntegrable μ f) (U : X) :
    SimpleIntegrable (μ.restrict U) f := by
  refine ⟨hf.isSimple, ?_⟩
  have h := simpleIntegralOn_mono_region μ (U := U) le_top hf.isSimple.isNonnegSimple_abs
  rw [simpleIntegralOn_top] at h
  exact ne_top_of_le_ne_top hf.abs_finite h

/-- Local integrability on a clopen gives global integrability after cutting by its indicator. -/
theorem char_mul_of_restrict {μ : SigmaValuation X} {S : Clopen X} {f : C X}
    (hf : SimpleIntegrable (μ.restrict S.elt) f) : SimpleIntegrable μ (S.χ * f) := by
  have hp := hf.isSimple.isNonnegSimple_posPart.char_mul S
  have hn := hf.isSimple.isNonnegSimple_negPart.char_mul S
  have hpfin : simpleIntegral μ (S.χ * C.posPart f) hp ≠ ⊤ := by
    rw [← simpleIntegralOn_eq_char_mul μ S hf.isSimple.isNonnegSimple_posPart]
    exact hf.pos_finite
  have hnfin : simpleIntegral μ (S.χ * C.negPart f) hn ≠ ⊤ := by
    rw [← simpleIntegralOn_eq_char_mul μ S hf.isSimple.isNonnegSimple_negPart]
    exact hf.neg_finite
  have hi := ((hp.integrable_iff μ).mpr hpfin).sub ((hn.integrable_iff μ).mpr hnfin)
  have he : S.χ * f = S.χ * C.posPart f - S.χ * C.negPart f := by
    have hd : f = C.posPart f - C.negPart f := C.self_eq_posPart_sub_negPart f
    rw [← mul_sub, ← hd]
  simpa only [← he] using hi

/-- Clopen cutting preserves global integrability. -/
theorem char_mul {μ : SigmaValuation X} {f : C X} (hf : SimpleIntegrable μ f)
    (S : Clopen X) : SimpleIntegrable μ (S.χ * f) := (hf.restrict S.elt).char_mul_of_restrict

theorem mul_char {μ : SigmaValuation X} {f : C X} (hf : SimpleIntegrable μ f)
    (S : Clopen X) : SimpleIntegrable μ (f * S.χ) := by simpa [mul_comm] using hf.char_mul S

end SimpleIntegrable

/-- Signed integral over an open, requiring integrability only on that open. -/
noncomputable def signedSimpleIntegralOn (μ : SigmaValuation X) (U : X) (f : C X)
    (hf : SimpleIntegrable (μ.restrict U) f) : ℝ := signedSimpleIntegral (μ.restrict U) f hf

/-- Compute over a region using any partition representation. -/
theorem signedSimpleIntegralOn_eq_sum (μ : SigmaValuation X) (U : X) {f : C X}
    (hf : SimpleIntegrable (μ.restrict U) f) {s : SimpleRep X}
    (hs : s.IsDisjointCover) (he : s.eval = f) :
    signedSimpleIntegralOn μ U f hf =
      (s.map fun a => (a.1 : ℝ) * (μ (U ⊓ a.2.elt)).toReal).sum :=
  signedSimpleIntegral_eq_sum (μ.restrict U) hf hs he

/-- On a clopen, signed restriction agrees with multiplication by the indicator. -/
theorem signedSimpleIntegralOn_eq_char_mul (μ : SigmaValuation X) (S : Clopen X) {f : C X}
    (hf : SimpleIntegrable (μ.restrict S.elt) f) :
    signedSimpleIntegralOn μ S.elt f hf =
      signedSimpleIntegral μ (S.χ * f) hf.char_mul_of_restrict := by
  have hp := hf.isSimple.isNonnegSimple_posPart.char_mul S
  have hn := hf.isSimple.isNonnegSimple_negPart.char_mul S
  have hep := simpleIntegralOn_eq_char_mul μ S hf.isSimple.isNonnegSimple_posPart
  have hen := simpleIntegralOn_eq_char_mul μ S hf.isSimple.isNonnegSimple_negPart
  have hpfin : simpleIntegral μ (S.χ * C.posPart f) hp ≠ ⊤ := by rw [← hep]; exact hf.pos_finite
  have hnfin : simpleIntegral μ (S.χ * C.negPart f) hn ≠ ⊤ := by rw [← hen]; exact hf.neg_finite
  have he : S.χ * f = S.χ * C.posPart f - S.χ * C.negPart f := by
    have hd : f = C.posPart f - C.negPart f := C.self_eq_posPart_sub_negPart f
    rw [← mul_sub, ← hd]
  rw [signedSimpleIntegral_of_difference μ hf.char_mul_of_restrict hp hn hpfin hnfin he,
    ← hep, ← hen]
  rfl

theorem signedSimpleIntegralOn_eq_mul_char (μ : SigmaValuation X) (S : Clopen X) {f : C X}
    (hf : SimpleIntegrable (μ.restrict S.elt) f) :
    signedSimpleIntegralOn μ S.elt f hf =
      signedSimpleIntegral μ (f * S.χ) (by simpa [mul_comm] using hf.char_mul_of_restrict) := by
  simpa [mul_comm] using signedSimpleIntegralOn_eq_char_mul μ S hf

@[simp] theorem signedSimpleIntegralOn_top (μ : SigmaValuation X) {f : C X}
    (hf : SimpleIntegrable μ f) :
    signedSimpleIntegralOn μ ⊤ f (hf.restrict ⊤) = signedSimpleIntegral μ f hf := by
  simpa using signedSimpleIntegralOn_eq_char_mul μ (⊤ : Clopen X) (hf.restrict ⊤)

@[simp] theorem signedSimpleIntegralOn_bot (μ : SigmaValuation X) {f : C X}
    (hf : SimpleIntegrable (μ.restrict ⊥) f) : signedSimpleIntegralOn μ ⊥ f hf = 0 := by
  simpa using signedSimpleIntegralOn_eq_char_mul μ (⊥ : Clopen X) hf

@[simp] theorem signedSimpleIntegralOn_zero (μ : SigmaValuation X) (U : X) :
    signedSimpleIntegralOn μ U 0 (SimpleIntegrable.zero _) = 0 := signedSimpleIntegral_zero _

theorem signedSimpleIntegralOn_add (μ : SigmaValuation X) (U : X) {f g : C X}
    (hf : SimpleIntegrable (μ.restrict U) f) (hg : SimpleIntegrable (μ.restrict U) g) :
    signedSimpleIntegralOn μ U (f + g) (hf.add hg) =
      signedSimpleIntegralOn μ U f hf + signedSimpleIntegralOn μ U g hg :=
  signedSimpleIntegral_add _ hf hg

theorem signedSimpleIntegralOn_neg (μ : SigmaValuation X) (U : X) {f : C X}
    (hf : SimpleIntegrable (μ.restrict U) f) :
    signedSimpleIntegralOn μ U (-f) hf.neg = -signedSimpleIntegralOn μ U f hf :=
  signedSimpleIntegral_neg _ hf

theorem signedSimpleIntegralOn_sub (μ : SigmaValuation X) (U : X) {f g : C X}
    (hf : SimpleIntegrable (μ.restrict U) f) (hg : SimpleIntegrable (μ.restrict U) g) :
    signedSimpleIntegralOn μ U (f - g) (hf.sub hg) =
      signedSimpleIntegralOn μ U f hf - signedSimpleIntegralOn μ U g hg :=
  signedSimpleIntegral_sub _ hf hg

theorem signedSimpleIntegralOn_rat_smul (μ : SigmaValuation X) (U : X) {f : C X}
    (hf : SimpleIntegrable (μ.restrict U) f) (q : ℚ) :
    signedSimpleIntegralOn μ U ((q : ℝ) • f) (hf.rat_smul q) =
      (q : ℝ) * signedSimpleIntegralOn μ U f hf := signedSimpleIntegral_rat_smul _ hf q

/-- Monotonicity in the integrand for a fixed integration region. -/
theorem signedSimpleIntegralOn_mono (μ : SigmaValuation X) (U : X) {f g : C X}
    (hf : SimpleIntegrable (μ.restrict U) f) (hg : SimpleIntegrable (μ.restrict U) g)
    (h : C.AnLE' f g) : signedSimpleIntegralOn μ U f hf ≤ signedSimpleIntegralOn μ U g hg :=
  signedSimpleIntegral_mono _ hf hg h

/-- The absolute-value bound only requires integrability on the region. -/
theorem abs_signedSimpleIntegralOn_le (μ : SigmaValuation X) (U : X) {f : C X}
    (hf : SimpleIntegrable (μ.restrict U) f) :
    |signedSimpleIntegralOn μ U f hf| ≤
      (simpleIntegralOn μ U (C.abs f) hf.isSimple.isNonnegSimple_abs).toReal :=
  abs_signedSimpleIntegral_le _ hf

/-- Splitting into a clopen and its complement recovers the signed integral. -/
theorem signedSimpleIntegralOn_add_compl (μ : SigmaValuation X) (S : Clopen X) {f : C X}
    (hf : SimpleIntegrable μ f) :
    signedSimpleIntegralOn μ S.elt f (hf.restrict S.elt) +
      signedSimpleIntegralOn μ S.compl f (hf.restrict S.compl) = signedSimpleIntegral μ f hf := by
  change signedSimpleIntegralOn μ S.elt f (hf.restrict S.elt) +
    signedSimpleIntegralOn μ (Sᶜ).elt f (hf.restrict (Sᶜ).elt) = _
  rw [signedSimpleIntegralOn_eq_char_mul μ S, signedSimpleIntegralOn_eq_char_mul μ Sᶜ]
  have he : S.χ * f + (Sᶜ).χ * f = f := by
    have hc := Clopen.χ_sup_of_disjoint S Sᶜ (by
      change (S ⊓ Sᶜ).elt = (⊥ : Clopen X).elt
      rw [inf_compl_eq_bot])
    have hc' : S.χ + (Sᶜ).χ = 1 := by
      change C.add S.χ (Sᶜ).χ = 1
      simpa using hc.symm
    rw [← add_mul, hc', one_mul]
  simpa only [he] using (signedSimpleIntegral_add μ (hf.char_mul S) (hf.char_mul Sᶜ)).symm

end LocaleLean.Integration
