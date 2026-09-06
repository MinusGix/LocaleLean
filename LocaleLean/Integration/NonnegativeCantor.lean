/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.Nonnegative
import LocaleLean.Integration.CantorConvergence

/-! # Bundled nonnegative integration on Cantor space -/
namespace LocaleLean.Integration.NonnegFunction
open Reals TopologicalSpace
variable {α : Type*} [TopologicalSpace α]

/-- Bundle an ordinary continuous function with its pointwise nonnegativity proof. -/
noncomputable def ofContinuous (f : α → ℝ) (hf : Continuous f) (hn : ∀ x, 0 ≤ f x) :
    NonnegFunction (Opens α) :=
  ⟨C.ofContinuous f hf, (C.anLE'_iff_evaluate_le _ _).mpr (fun x => by
    simpa only [C.evaluate_zero, C.evaluate_ofContinuous] using hn x)⟩

@[simp] theorem toC_ofContinuous (f : α → ℝ) (hf : Continuous f) (hn : ∀ x, 0 ≤ f x) :
    (ofContinuous f hf hn).toC = C.ofContinuous f hf := rfl

@[simp] theorem evaluate_ofContinuous (f : α → ℝ) (hf : Continuous f) (hn : ∀ x, 0 ≤ f x)
    (x : α) : C.evaluate (ofContinuous f hf hn).toC x = f x := C.evaluate_ofContinuous f hf x

end LocaleLean.Integration.NonnegFunction

namespace CantorSpace
open Reals TopologicalSpace LocaleLean.Integration MeasureTheory
open scoped ENNReal

/-- The bundled integral agrees with the classical nonnegative integral. -/
theorem nonnegIntegral_eq_lintegral (ν : Measure (ℕ → Bool)) [IsFiniteMeasure ν]
    (f : NonnegFunction (Opens (ℕ → Bool))) :
    nonnegIntegral (SigmaValuation.ofMeasure ν) f =
      ∫⁻ x, ENNReal.ofReal (C.evaluate f.toC x) ∂ν :=
  lowerIntegral_eq_lintegral ν f.nonneg

/-- Fair-coin expectation computes the same bundled nonnegative integral. -/
theorem nonnegIntegral_eq_continuousExpectation (f : NonnegFunction (Opens (ℕ → Bool))) :
    nonnegIntegral cantorValuation f = ENNReal.ofReal (continuousExpectation f.toC) :=
  lowerIntegral_eq_continuousExpectation f.nonneg

/-- Additivity on Cantor space needs no separate nonnegativity arguments from the caller. -/
theorem nonnegIntegral_add (ν : Measure (ℕ → Bool)) [IsFiniteMeasure ν]
    (f g : NonnegFunction (Opens (ℕ → Bool))) :
    nonnegIntegral (SigmaValuation.ofMeasure ν) (f.add g) =
      nonnegIntegral (SigmaValuation.ofMeasure ν) f +
        nonnegIntegral (SigmaValuation.ofMeasure ν) g :=
  lowerIntegral_add ν f.toC g.toC f.nonneg g.nonneg

/-- Region integration uses the same bundled input and the existing restricted valuation. -/
theorem integralValuation_eq_nonnegIntegral (ν : Measure (ℕ → Bool)) [IsFiniteMeasure ν]
    (f : NonnegFunction (Opens (ℕ → Bool))) (U : Opens (ℕ → Bool)) :
    integralValuation ν f.toC U = nonnegIntegral ((SigmaValuation.ofMeasure ν).restrict U) f :=
  integralValuation_eq_restricted_lower ν f.toC f.nonneg U

end CantorSpace
