/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.Lattice

/-! # Restricted simple integration

Integrating over an open `U : X` uses the existing restricted valuation
`V ↦ μ (U ⊓ V)`. For clopen regions this equals integrating the function
multiplied by the region's characteristic function.
-/

universe u
namespace LocaleLean.Integration
open Reals
open scoped ENNReal
variable {X : Type u} [SigmaFrame X]

namespace SimpleRep

theorem Nonneg.inter {s : SimpleRep X} (hs : Nonneg s) (S : Clopen X) :
    Nonneg (s.inter S) := by
  intro a ha
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
  exact hs b hb

/-- Restricting the valuation agrees with intersecting every expression domain. -/
theorem weightedSum_restrict (μ : SigmaValuation X) (S : Clopen X) (s : SimpleRep X) :
    weightedSum (μ.restrict S.elt) s = weightedSum μ (inter S s) := by
  simp only [weightedSum, inter, List.map_map, Function.comp_def]
  rfl

/-- Enlarging the integration region can only increase the weighted sum. -/
theorem weightedSum_restrict_mono (μ : SigmaValuation X) {U V : X} (h : U ≤ V)
    (s : SimpleRep X) : weightedSum (μ.restrict U) s ≤ weightedSum (μ.restrict V) s := by
  induction s with
  | nil => exact le_rfl
  | cons a s ih =>
    simp only [weightedSum_cons, SigmaValuation.restrict_apply]
    exact add_le_add (mul_le_mul_right (μ.mono (inf_le_inf_right a.2.elt h)) _) ih

end SimpleRep

namespace IsNonnegSimple

/-- Cutting a nonnegative simple function down to a clopen region preserves simplicity. -/
theorem char_mul {f : C X} (hf : IsNonnegSimple f) (S : Clopen X) :
    IsNonnegSimple (S.χ * f) := by
  obtain ⟨s, _, hs, rfl⟩ := hf
  simpa using of_rep (hs.inter S)

theorem mul_char {f : C X} (hf : IsNonnegSimple f) (S : Clopen X) :
    IsNonnegSimple (f * S.χ) := by simpa [mul_comm] using hf.char_mul S

end IsNonnegSimple

/-- Integral over an open, defined by restricting the valuation. -/
noncomputable def simpleIntegralOn (μ : SigmaValuation X) (U : X) (f : C X)
    (hf : IsNonnegSimple f) : ℝ≥0∞ := simpleIntegral (μ.restrict U) f hf

/-- The finite intersection formula, valid for overlapping nonnegative expressions. -/
theorem simpleIntegralOn_eq_sum (μ : SigmaValuation X) (U : X) {f : C X}
    (hf : IsNonnegSimple f) {s : SimpleRep X} (hs : s.Nonneg) (he : s.eval = f) :
    simpleIntegralOn μ U f hf =
      (s.map fun a => ENNReal.ofReal (a.1 : ℝ) * μ (U ⊓ a.2.elt)).sum :=
  simpleIntegral_eq_weightedSum_of_nonneg (μ.restrict U) hf hs he

/-- For a clopen region, restriction is multiplication by its indicator. -/
theorem simpleIntegralOn_eq_char_mul (μ : SigmaValuation X) (S : Clopen X)
    {f : C X} (hf : IsNonnegSimple f) :
    simpleIntegralOn μ S.elt f hf = simpleIntegral μ (S.χ * f) (hf.char_mul S) := by
  rw [simpleIntegralOn, simpleIntegral_eq_weightedSum (μ.restrict S.elt) _
    hf.choose_spec.1 hf.choose_spec.2.2]
  rw [SimpleRep.weightedSum_restrict]
  symm
  apply simpleIntegral_eq_weightedSum_of_nonneg μ _ (hf.choose_spec.2.1.inter S)
  rw [SimpleRep.eval_inter, hf.choose_spec.2.2]

theorem simpleIntegralOn_eq_mul_char (μ : SigmaValuation X) (S : Clopen X)
    {f : C X} (hf : IsNonnegSimple f) :
    simpleIntegralOn μ S.elt f hf = simpleIntegral μ (f * S.χ) (hf.mul_char S) := by
  simpa [mul_comm] using simpleIntegralOn_eq_char_mul μ S hf

@[simp] theorem simpleIntegralOn_top (μ : SigmaValuation X) {f : C X}
    (hf : IsNonnegSimple f) : simpleIntegralOn μ ⊤ f hf = simpleIntegral μ f hf := by
  simpa using simpleIntegralOn_eq_char_mul μ (⊤ : Clopen X) hf

@[simp] theorem simpleIntegralOn_bot (μ : SigmaValuation X) {f : C X}
    (hf : IsNonnegSimple f) : simpleIntegralOn μ ⊥ f hf = 0 := by
  simpa using simpleIntegralOn_eq_char_mul μ (⊥ : Clopen X) hf

@[simp] theorem simpleIntegralOn_zero (μ : SigmaValuation X) (U : X) :
    simpleIntegralOn μ U 0 IsNonnegSimple.zero = 0 := simpleIntegral_zero _

@[simp] theorem simpleIntegralOn_char (μ : SigmaValuation X) (U : X) (S : Clopen X) :
    simpleIntegralOn μ U S.χ (IsNonnegSimple.char S) = μ (U ⊓ S.elt) :=
  simpleIntegral_char _ _

theorem simpleIntegralOn_add (μ : SigmaValuation X) (U : X) {f g : C X}
    (hf : IsNonnegSimple f) (hg : IsNonnegSimple g) :
    simpleIntegralOn μ U (f + g) (hf.add hg) =
      simpleIntegralOn μ U f hf + simpleIntegralOn μ U g hg :=
  simpleIntegral_add _ hf hg

theorem simpleIntegralOn_rat_smul (μ : SigmaValuation X) (U : X) {f : C X}
    (hf : IsNonnegSimple f) {q : ℚ} (hq : 0 ≤ q) :
    simpleIntegralOn μ U ((q : ℝ) • f) (hf.rat_smul hq) =
      ENNReal.ofReal (q : ℝ) * simpleIntegralOn μ U f hf :=
  simpleIntegral_rat_smul _ hf hq

/-- Monotonicity in the function, with the integration region fixed. -/
theorem simpleIntegralOn_mono (μ : SigmaValuation X) (U : X) {f g : C X}
    (hf : IsNonnegSimple f) (hg : IsNonnegSimple g) (h : C.AnLE' f g) :
    simpleIntegralOn μ U f hf ≤ simpleIntegralOn μ U g hg :=
  simpleIntegral_mono _ hf hg h

/-- Monotonicity in the integration region, with the function fixed. -/
theorem simpleIntegralOn_mono_region (μ : SigmaValuation X) {U V : X} (h : U ≤ V)
    {f : C X} (hf : IsNonnegSimple f) :
    simpleIntegralOn μ U f hf ≤ simpleIntegralOn μ V f hf :=
  SimpleRep.weightedSum_restrict_mono μ h hf.choose

/-- Two successive restrictions intersect their regions. -/
theorem simpleIntegralOn_restrict (μ : SigmaValuation X) (U V : X) {f : C X}
    (hf : IsNonnegSimple f) :
    simpleIntegralOn (μ.restrict U) V f hf = simpleIntegralOn μ (U ⊓ V) f hf := by
  have h : (μ.restrict U).restrict V = μ.restrict (U ⊓ V) := by
    ext W
    simp only [SigmaValuation.restrict_apply, inf_assoc]
  unfold simpleIntegralOn
  rw [h]

/-- Cutting the function by an indicator intersects the integration region. -/
theorem simpleIntegralOn_char_mul (μ : SigmaValuation X) (U : X) (S : Clopen X)
    {f : C X} (hf : IsNonnegSimple f) :
    simpleIntegralOn μ U (S.χ * f) (hf.char_mul S) =
      simpleIntegralOn μ (U ⊓ S.elt) f hf := by
  rw [simpleIntegralOn, ← simpleIntegralOn_eq_char_mul, simpleIntegralOn_restrict]

/-- Additivity over disjoint clopen regions. -/
theorem simpleIntegralOn_sup_of_disjoint (μ : SigmaValuation X) {S T : Clopen X}
    (h : Disjoint S T) {f : C X} (hf : IsNonnegSimple f) :
    simpleIntegralOn μ (S ⊔ T).elt f hf =
      simpleIntegralOn μ S.elt f hf + simpleIntegralOn μ T.elt f hf := by
  have he : (S ⊔ T).χ = S.χ + T.χ := Clopen.χ_sup_of_disjoint S T (by
    change (S ⊓ T).elt = (⊥ : Clopen X).elt
    rw [h.eq_bot])
  rw [simpleIntegralOn_eq_char_mul, simpleIntegralOn_eq_char_mul,
    simpleIntegralOn_eq_char_mul]
  simpa [← add_mul, ← he] using
    simpleIntegral_add μ (hf.char_mul S) (hf.char_mul T)

/-- Splitting a region from its complement preserves the whole integral. -/
theorem simpleIntegralOn_add_compl (μ : SigmaValuation X) (S : Clopen X)
    {f : C X} (hf : IsNonnegSimple f) :
    simpleIntegralOn μ S.elt f hf + simpleIntegralOn μ S.compl f hf =
      simpleIntegral μ f hf := by
  simpa using (simpleIntegralOn_sup_of_disjoint μ
    (S := S) (T := Sᶜ) disjoint_compl_right hf).symm

end LocaleLean.Integration
