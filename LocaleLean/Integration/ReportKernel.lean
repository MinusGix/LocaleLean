/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.PriceOrder

/-! # Integration against a pointfree probability kernel

The probability of a test is a nonnegative lower function on the
reporting space. Rational horizontal sums integrate any lower prize.
The joint-mass equations extend to these integrals, including infinity.
-/

open scoped LocaleIntegral ENNReal
namespace LocaleLean.Integration.Conditioning
open SigmaValuation SigmaCompleteLattice LowerFunction
noncomputable section
universe u
variable {X Y A : Type u} [SigmaFrame X] [SigmaFrame Y] [SigmaFrame A]

/-- Probabilities indexed by opens. The arguments are the experiment
and the space on which the answers are displayed. -/
structure ReportKernel (Y A : Type u) [SigmaFrame Y] [SigmaFrame A] where
  val : Y → 𝓛₊ A
  empty : val ⊥ = 0
  full : val ⊤ = 1
  mono : Monotone val
  modular : ∀ E F, val E + val F = val (E ⊔ F) + val (E ⊓ F)
  increasing : ∀ E : ℕ → Y, Monotone E → val (σSup E) = supSeq fun n => val (E n)

namespace ReportKernel

variable (K : ReportKernel Y A)

/-- Use only the displayed probabilities of rational strict upper cuts. -/
def integrate (f : 𝓛₊ Y) : 𝓛₊ A := Horizontal.functionArea fun q => K.val (f.above q)

theorem integrate_mono : Monotone K.integrate :=
  fun _ _ h => Horizontal.functionArea_mono fun q => K.mono (h q)

theorem integrate_supSeq {f : ℕ → 𝓛₊ Y} (hf : Monotone f) :
    K.integrate (supSeq f) = supSeq fun n => K.integrate (f n) := by
  have e (q : ℚ) : K.val ((supSeq f).above q) =
      supSeq fun n => K.val ((f n).above q) :=
    K.increasing (fun n => (f n).above q) fun _ _ h => hf h q
  simp only [integrate, e]
  exact Horizontal.functionArea_limit (v := fun n q => K.val ((f n).above q))
    (fun _ _ h q => K.mono (hf h q)) (fun n _ _ h => K.mono ((f n).antitone h))

theorem integrate_step (c : ℚ) (E : Y) :
    K.integrate (LowerFunction.step c E) = ofRat c * K.val E := by
  apply Horizontal.functionArea_step (w := fun q => K.val ((LowerFunction.step c E).above q))
    (fun _ _ h => K.mono ((LowerFunction.step c E).antitone h))
  intro q hq
  rw [step_above, ite_eq_right (not_lt.mpr hq)]
  split
  · rfl
  · exact K.empty

@[simp] theorem integrate_indicator (E : Y) : K.integrate (𝟙ₒ E) = K.val E := by
  rw [indicator, integrate_step]
  exact one_mul _

/-- The same reporting base maps into the experiment and into the
space carrying the displays. Only joint masses on old reports occur. -/
def Calibrated (b : X →σ Y) (ν : SigmaValuation Y) (r : X →σ A) (α : SigmaValuation A) : Prop :=
  ∀ E U, (K.val E •ₗ α) (r U) = ν (E ⊓ b U)

variable {K} {b : X →σ Y} {ν : SigmaValuation Y} {r : X →σ A} {α : SigmaValuation A}

theorem Calibrated.on_report (h : K.Calibrated b ν r α) (f : 𝓛₊ Y) (U : X) :
    (K.integrate f •ₗ α) (r U) = (f •ₗ ν) (b U) := by
  rw [layerValuation_apply, integrate, Horizontal.layerIntegral_functionArea _
    (show Antitone (fun q => K.val (f.above q)) from fun _ _ le => K.mono (f.antitone le))]
  change Horizontal.area (fun q => (K.val (f.above q) •ₗ α) (r U)) = _
  simp only [h _ _, layerValuation_apply, layerIntegral, restrict_apply, inf_comm (b U)]

theorem Calibrated.total (h : K.Calibrated b ν r α) (f : 𝓛₊ Y) :
    (∫ₗ K.integrate f ∂α) = ∫ₗ f ∂ν := by
  simpa only [SigmaFrameHom.map_top, layerValuation_top] using h.on_report f ⊤

end ReportKernel
end
end LocaleLean.Integration.Conditioning
