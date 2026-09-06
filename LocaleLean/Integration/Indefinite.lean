/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.Restriction

/-! # The indefinite simple integral is a valuation

A nonnegative simple function weights a valuation to give a new valuation on
its σ-frame: `U ↦ simpleIntegralOn μ U f hf`. Modularity and countable continuity
pass through the finite weighted sum, without a finiteness assumption.
-/

universe u
namespace LocaleLean.Integration
open Reals SigmaCompleteLattice
open scoped ENNReal
variable {X : Type u} [SigmaFrame X]

namespace SimpleRep

/-- The weighted intersection sum inherits modularity from the valuation. -/
theorem weightedSum_restrict_modular (μ : SigmaValuation X) (s : SimpleRep X) (U V : X) :
    weightedSum (μ.restrict U) s + weightedSum (μ.restrict V) s =
      weightedSum (μ.restrict (U ⊔ V)) s + weightedSum (μ.restrict (U ⊓ V)) s := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    have hm := (μ.restrict a.2.elt).modular U V
    simp only [SigmaValuation.restrict_apply, inf_comm a.2.elt] at hm
    simp only [weightedSum_cons, SigmaValuation.restrict_apply]
    calc
      _ = ENNReal.ofReal (a.1 : ℝ) * (μ (U ⊓ a.2.elt) + μ (V ⊓ a.2.elt)) +
          (weightedSum (μ.restrict U) s + weightedSum (μ.restrict V) s) := by
        rw [mul_add]; ac_rfl
      _ = _ := by rw [hm, ih, mul_add]; ac_rfl

/-- An increasing union commutes with the finite weighted intersection sum. -/
theorem weightedSum_restrict_sigmaSup (μ : SigmaValuation X) (s : SimpleRep X)
    {U : ℕ → X} (hU : Monotone U) :
    weightedSum (μ.restrict (σSup U)) s = ⨆ n, weightedSum (μ.restrict (U n)) s := by
  induction s with
  | nil => simp
  | cons a s ih =>
    have hc := (μ.restrict a.2.elt).σcontinuous hU
    simp only [SigmaValuation.restrict_apply, inf_comm a.2.elt] at hc
    simp only [weightedSum_cons, SigmaValuation.restrict_apply]
    rw [hc, ih, ENNReal.mul_iSup]
    apply ENNReal.iSup_add_iSup_of_monotone
    · intro i j hij
      exact mul_le_mul_right (μ.mono (inf_le_inf_right a.2.elt (hU hij))) _
    · intro i j hij
      exact weightedSum_restrict_mono μ (hU hij) s

end SimpleRep

/-- The valuation obtained by weighting `μ` with a nonnegative simple function. -/
noncomputable def simpleIntegralValuation (μ : SigmaValuation X) (f : C X)
    (hf : IsNonnegSimple f) : SigmaValuation X where
  toFun U := simpleIntegralOn μ U f hf
  map_bot' := simpleIntegralOn_bot μ hf
  monotone' := fun _ _ h => simpleIntegralOn_mono_region μ h hf
  modular' := SimpleRep.weightedSum_restrict_modular μ hf.choose
  σcontinuous' := fun _ h => SimpleRep.weightedSum_restrict_sigmaSup μ hf.choose h

@[simp] theorem simpleIntegralValuation_apply (μ : SigmaValuation X) {f : C X}
    (hf : IsNonnegSimple f) (U : X) :
    simpleIntegralValuation μ f hf U = simpleIntegralOn μ U f hf := rfl

/-- The total mass of the weighted valuation is the whole simple integral. -/
@[simp] theorem simpleIntegralValuation_top (μ : SigmaValuation X) {f : C X}
    (hf : IsNonnegSimple f) :
    simpleIntegralValuation μ f hf ⊤ = simpleIntegral μ f hf := simpleIntegralOn_top μ hf

/-- Weighting by an indicator recovers the original restricted valuation. -/
@[simp] theorem simpleIntegralValuation_char (μ : SigmaValuation X) (S : Clopen X) :
    simpleIntegralValuation μ S.χ (IsNonnegSimple.char S) = μ.restrict S.elt := by
  ext U
  simp [inf_comm]

/-- Weighting by the constant one leaves the valuation unchanged. -/
@[simp] theorem simpleIntegralValuation_one (μ : SigmaValuation X) :
    simpleIntegralValuation μ 1 (by simpa using IsNonnegSimple.char (⊤ : Clopen X)) = μ := by
  ext U
  have h := simpleIntegralOn_char μ U (⊤ : Clopen X)
  simpa using h

/-- Restricting the weighted valuation agrees with first restricting the original one. -/
theorem simpleIntegralValuation_restrict (μ : SigmaValuation X) (U : X) {f : C X}
    (hf : IsNonnegSimple f) :
    (simpleIntegralValuation μ f hf).restrict U = simpleIntegralValuation (μ.restrict U) f hf := by
  ext V
  exact (simpleIntegralOn_restrict μ U V hf).symm

/-- Modularity now holds for arbitrary open integration regions. -/
theorem simpleIntegralOn_modular (μ : SigmaValuation X) (U V : X) {f : C X}
    (hf : IsNonnegSimple f) :
    simpleIntegralOn μ U f hf + simpleIntegralOn μ V f hf =
      simpleIntegralOn μ (U ⊔ V) f hf + simpleIntegralOn μ (U ⊓ V) f hf :=
  (simpleIntegralValuation μ f hf).modular U V

/-- Continuity from below for integration regions, with the integrand fixed. -/
theorem simpleIntegralOn_sigmaSup (μ : SigmaValuation X) {U : ℕ → X} (hU : Monotone U)
    {f : C X} (hf : IsNonnegSimple f) :
    simpleIntegralOn μ (σSup U) f hf = ⨆ n, simpleIntegralOn μ (U n) f hf :=
  (simpleIntegralValuation μ f hf).σcontinuous hU

/-- Countable additivity over disjoint opens follows from the valuation API. -/
theorem simpleIntegralOn_countably_additive (μ : SigmaValuation X) {U : ℕ → X}
    (hU : ∀ i j, i ≠ j → Disjoint (U i) (U j)) {f : C X} (hf : IsNonnegSimple f) :
    simpleIntegralOn μ (σSup U) f hf = ∑' n, simpleIntegralOn μ (U n) f hf :=
  (simpleIntegralValuation μ f hf).countably_additive hU

/-- Finite total integral is exactly finite total mass of the weighted valuation. -/
theorem simpleIntegralValuation_isFinite_iff (μ : SigmaValuation X) {f : C X}
    (hf : IsNonnegSimple f) :
    SigmaValuation.IsFiniteValuation (simpleIntegralValuation μ f hf) ↔
      simpleIntegral μ f hf ≠ ⊤ := by
  constructor
  · intro h
    simpa using h.measure_top_lt_top
  · intro h
    exact ⟨by simpa using h⟩

/-- A nonnegative simple density of integral one gives a probability valuation. -/
theorem simpleIntegralValuation_isProbability_iff (μ : SigmaValuation X) {f : C X}
    (hf : IsNonnegSimple f) :
    SigmaValuation.IsProbabilityValuation (simpleIntegralValuation μ f hf) ↔
      simpleIntegral μ f hf = 1 := by
  constructor
  · intro h
    simpa using h.measure_top
  · intro h
    exact ⟨by simpa using h⟩

end LocaleLean.Integration
