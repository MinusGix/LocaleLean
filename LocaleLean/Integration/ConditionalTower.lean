/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.ConditionalKernel

/-! # The tower law for integration against continuous conditional laws

The intermediate probabilities may be displayed on any refinement of
the intermediate reports. The first law prices events on that display
space. Both answers live on the same final display space.

Uniqueness for integrable lower functions suffices. Approximation by
finite staircases then gives equality for arbitrary lower functions.
-/

open scoped LocaleIntegral ENNReal
namespace LocaleLean.Integration.Conditioning
open SigmaValuation SigmaCompleteLattice SignedLayer LowerFunction
open SigmaSublocale (IsFitted)
noncomputable section
universe u
variable {X Y Z A B : Type u} [SigmaFrame X] [SigmaFrame Y] [SigmaFrame Z]
  [SigmaFrame A] [SigmaFrame B] {α : SigmaValuation A} {β : SigmaValuation B}
  {μ : SigmaValuation X} {ν : SigmaValuation Y} {ρ : SigmaValuation Z}

theorem DeterminesClasses.unique_lower [IsFiniteValuation α] {r : X →σ A}
    (det : DeterminesClasses r α) (faith : Random.IsFaithful α)
    {f g : 𝓛₊ A} (hf : (∫ₗ f ∂α) ≠ ⊤) (hg : (∫ₗ g ∂α) ≠ ⊤)
    (cal : ∀ U, (f •ₗ α) (r U) = (g •ₗ α) (r U)) : f = g := by
  let p : IntegrablePair α := ⟨f, g, hf, hg⟩
  have z : mk p = 0 := by
    apply det
    intro U
    rw [integralOn_zero, integralOn_mk, IntegrablePair.integralOn]
    exact sub_eq_zero.mpr (congrArg ENNReal.toReal (cal U))
  apply eq_of_layerValuation_eq α faith hf
  apply SigmaValuation.ext
  intro V
  apply (ENNReal.toReal_eq_toReal_iff' (p.pos_fin_on V) (p.neg_fin_on V)).mp
  apply sub_eq_zero.mp
  change (mk p).integralOn V = 0
  rw [z, integralOn_zero]

private theorem staircase_finite [IsFiniteValuation ρ] (f : 𝓛₊ Z) (a : ℚ) (l : List ℚ) :
    (∫ₗ LowerFunction.staircase f a l ∂ρ) ≠ ⊤ := by
  induction l generalizing a with
  | nil => simp [LowerFunction.staircase]
  | cons b l ih =>
    rw [LowerFunction.staircase, layerIntegral_add, layerIntegral_step]
    exact ENNReal.add_ne_top.mpr ⟨ih _, ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ρ.measure_ne_top _)⟩

namespace ReportKernel
variable {b : X →σ Y} {c : Y →σ Z} {r : X →σ A} {j : Y →σ B}
  {K : ReportKernel B A} {I : ReportKernel Z B} {D : ReportKernel Z A}

theorem tower_finite [IsFiniteValuation α] (faith : Random.IsFaithful α)
    (det : DeterminesClasses r α) (first : K.Calibrated (j.comp b) β r α)
    (second : I.Calibrated c ρ j β) (direct : D.Calibrated (c.comp b) ρ r α)
    {f : 𝓛₊ Z} (fin : (∫ₗ f ∂ρ) ≠ ⊤) :
    K.integrate (I.integrate f) = D.integrate f := by
  apply det.unique_lower faith
  · rwa [first.total, second.total]
  · rwa [direct.total]
  intro U
  rw [first.on_report, direct.on_report]
  exact second.on_report f (b U)

/-- Compute the conditional integral twice or along the composite.
Only the final reporting map must determine signed classes. -/
theorem tower [IsFiniteValuation α] [IsFiniteValuation ρ] (faith : Random.IsFaithful α)
    (det : DeterminesClasses r α) (first : K.Calibrated (j.comp b) β r α)
    (second : I.Calibrated c ρ j β) (direct : D.Calibrated (c.comp b) ρ r α)
    (f : 𝓛₊ Z) : K.integrate (I.integrate f) = D.integrate f := by
  obtain ⟨L, _, mono, eq⟩ := exists_staircase f
  have im : Monotone (fun n => I.integrate (f.staircase 0 (L n))) := I.integrate_mono.comp mono
  rw [← eq, I.integrate_supSeq mono, K.integrate_supSeq im,
    D.integrate_supSeq mono]
  exact congrArg supSeq (funext fun n =>
    tower_finite faith det first second direct (staircase_finite f 0 (L n)))

theorem tower_event [IsFiniteValuation α] [IsFiniteValuation ρ] (faith : Random.IsFaithful α)
    (det : DeterminesClasses r α) (first : K.Calibrated (j.comp b) β r α)
    (second : I.Calibrated c ρ j β) (direct : D.Calibrated (c.comp b) ρ r α)
    (E : Z) : K.integrate (I.val E) = D.val E := by
  simpa only [integrate_indicator] using tower faith det first second direct (𝟙ₒ E)

end ReportKernel

namespace Kernel
variable [IsFiniteValuation μ] [IsFiniteValuation ν] [IsFiniteValuation ρ]
  (fit : IsFitted X) (fy : IsFitted Y)
  (b : X →σ Y) (hm : ∀ U, ν (b U) = μ U) (c : Y →σ Z) (hc : ∀ V, ρ (c V) = ν V)

/-- The intermediate continuous prices live on the hull of Y, so
the first kernel takes events of that very hull as its input. -/
theorem tower (f : 𝓛₊ Z) :
    (law fit ((embed ν fy).comp b) (fun U => (mass_embed ν fy _).trans (hm U))).integrate
      ((law fy c hc).integrate f) =
    (law fit (c.comp b) (fun U => (hc _).trans (hm U))).integrate f :=
  ReportKernel.tower (faithful μ fit) (hull_classes fit)
    (calibrated fit ((embed ν fy).comp b) (fun U => (mass_embed ν fy _).trans (hm U)))
    (calibrated fy c hc) (calibrated fit (c.comp b) (fun U => (hc _).trans (hm U))) f

/-- Integrate the continuous intermediate conditional probability itself. -/
theorem tower_event (E : Z) :
    (law fit ((embed ν fy).comp b) (fun U => (mass_embed ν fy _).trans (hm U))).integrate
      (chance fy c hc E).toLower =
    (chance fit (c.comp b) (fun U => (hc _).trans (hm U)) E).toLower := by
  have e := tower fit fy b hm c hc (𝟙ₒ E)
  rw [ReportKernel.integrate_indicator, ReportKernel.integrate_indicator] at e
  exact e

end Kernel
end
end LocaleLean.Integration.Conditioning
