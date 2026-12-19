/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.Fubini
import LocaleLean.Integration.TonelliPoint
import LocaleLean.Integration.LayerComparison
import LocaleLean.Integration.Signed
import LocaleLean.LowerReals.AddComparison

/-! # Signed Fubini for absolutely integrable pointfree real functions

The input has both real cuts. Its inner integral need only be a signed
integrable class. The absolute integral controls the exceptional sections.
-/

open scoped LocaleIntegral ENNReal
namespace LocaleLean.Integration
open LowerFunction SigmaValuation
noncomputable section
universe u
variable {X Y : Type u} [SigmaFrame X] [SigmaFrame Y]
open Reals SigmaFrame SigmaFrame.Tensor

/-- The negative part as a nonnegative real function. -/
def NonnegFunction.negPart (F : C X) : NonnegFunction X :=
  ⟨C.negPart F, C.AnLE'_zero_negPart F⟩

theorem abs_toLower (F : C X) :
    (NonnegFunction.abs F).toLower =
      (NonnegFunction.posPart F).toLower + (NonnegFunction.negPart F).toLower := by
  rw [← NonnegFunction.toLower_add]
  exact congrArg NonnegFunction.toLower (NonnegFunction.ext (C.abs_eq_posPart_add_negPart F))

/-- Absolute integrability using the horizontal integral on all σ-frames. -/
def LayerIntegrable (μ : SigmaValuation X) (F : C X) : Prop :=
  (∫ₗ (NonnegFunction.abs F).toLower ∂μ) ≠ ⊤

variable {μ : SigmaValuation X} {ν : SigmaValuation Y} {F : C X}

theorem layerIntegrable_iff :
    LayerIntegrable μ F ↔ (∫ₗ (NonnegFunction.posPart F).toLower ∂μ) ≠ ⊤ ∧
      (∫ₗ (NonnegFunction.negPart F).toLower ∂μ) ≠ ⊤ := by
  rw [LayerIntegrable, abs_toLower, layerIntegral_add, ENNReal.add_ne_top]

def LayerIntegrable.parts (h : LayerIntegrable μ F) : IntegrablePair μ where
  pos := (NonnegFunction.posPart F).toLower
  neg := (NonnegFunction.negPart F).toLower
  pos_fin := (layerIntegrable_iff.mp h).1
  neg_fin := (layerIntegrable_iff.mp h).2

/-- The signed integral of an absolutely integrable pointfree real function. -/
def signedLayerIntegral (μ : SigmaValuation X) (F : C X) (h : LayerIntegrable μ F) : ℝ :=
  (SignedLayer.mk h.parts).integral

theorem SimpleIntegrable.layerIntegrable (h : SimpleIntegrable μ F) : LayerIntegrable μ F := by
  change (∫ₗ (NonnegFunction.ofSimple h.isSimple.isNonnegSimple_abs).toLower ∂μ) ≠ ⊤
  rw [layerIntegral_ofSimple]
  exact h.abs_finite

/-- Compatibility with the existing signed simple integral. -/
theorem signedLayerIntegral_ofSimple (h : SimpleIntegrable μ F) :
    signedLayerIntegral μ F h.layerIntegrable = signedSimpleIntegral μ F h := by
  rw [signedLayerIntegral, SignedLayer.integral_mk, signedSimpleIntegral,
    ← layerIntegral_ofSimple, ← layerIntegral_ofSimple]
  rfl

private theorem abs_pullback (h : X →σ Y) (f : C X) :
    (NonnegFunction.abs (C.pullback h f)).toLower = (NonnegFunction.abs f).toLower.pullback h := by
  ext q
  rw [NonnegFunction.toLower_above, NonnegFunction.toC_abs, ← C.abs_pullback, C.pullback_apply]
  rfl

variable [DecidableEq X] [DecidableEq Y] {G : C (X ⊗σ Y)}

theorem LayerIntegrable.swap (h : LayerIntegrable (μ ⊗ᵥ ν) G) :
    LayerIntegrable (ν ⊗ᵥ μ) (C.pullback Tensor.swap G) := by
  rw [LayerIntegrable, abs_pullback, layerIntegral_pullback _ _ _ (μ.prod_swap ν)]
  exact h

/-- Integrate one variable of a two-sided real function. -/
def signedInnerIntegral (h : LayerIntegrable (μ ⊗ᵥ ν) G) : SignedLayer μ :=
  SignedLayer.mk h.parts.inner

private theorem swap_parts (h : LayerIntegrable (μ ⊗ᵥ ν) G) :
    h.swap.parts = h.parts.flip := by
  have hp : h.swap.parts.pos = h.parts.flip.pos := by
    ext q
    change C.posPart (C.pullback Tensor.swap G) (upperRay q) =
      Tensor.swap (C.posPart G (upperRay q))
    rw [← C.posPart_pullback, C.pullback_apply]
  have hn : h.swap.parts.neg = h.parts.flip.neg := by
    ext q
    change C.negPart (C.pullback Tensor.swap G) (upperRay q) =
      Tensor.swap (C.negPart G (upperRay q))
    rw [← C.negPart_pullback, C.pullback_apply]
  exact IntegrablePair.ext hp hn

theorem integral_signedInnerIntegral (h : LayerIntegrable (μ ⊗ᵥ ν) G) :
    (signedInnerIntegral h).integral = signedLayerIntegral (μ ⊗ᵥ ν) G h :=
  (SignedLayer.mk h.parts).integral_inner

/-- Fubini under the single hypothesis that the product integral of |G| is finite. -/
theorem fubini_continuous (h : LayerIntegrable (μ ⊗ᵥ ν) G) :
    (signedInnerIntegral h).integral = (signedInnerIntegral h.swap).integral := by
  rw [signedInnerIntegral, signedInnerIntegral, swap_parts]
  exact fubini (SignedLayer.mk h.parts)

/-- On each integrable section, evaluating the canonical representative
really does give the signed integral with the first coordinate fixed. -/
theorem signedInnerIntegral_at (h : LayerIntegrable (μ ⊗ᵥ ν) G) (x : Point X)
    (hx : LayerIntegrable ν (C.pullback (slice x) G)) :
    (∫ₗ h.parts.inner.pos ∂(dirac x)).toReal - (∫ₗ h.parts.inner.neg ∂(dirac x)).toReal =
      signedLayerIntegral ν (C.pullback (slice x) G) hx := by
  have hp : hx.parts.pos = h.parts.pos.pullback (slice x) := by
    ext q
    change C.posPart (C.pullback (slice x) G) (upperRay q) =
      slice x (C.posPart G (upperRay q))
    rw [← C.posPart_pullback, C.pullback_apply]
  have hn : hx.parts.neg = h.parts.neg.pullback (slice x) := by
    ext q
    change C.negPart (C.pullback (slice x) G) (upperRay q) =
      slice x (C.negPart G (upperRay q))
    rw [← C.negPart_pullback, C.pullback_apply]
  rw [signedLayerIntegral, SignedLayer.integral_mk, hp, hn,
    ← layerIntegral_dirac_inner, ← layerIntegral_dirac_inner]
  rfl

/-- The open tests controlling the absolute integral of each section. -/
def sectionNorm (ν : SigmaValuation Y) (G : C (X ⊗σ Y)) : 𝓛₊ X :=
  innerIntegral ν (NonnegFunction.abs G).toLower

theorem LayerIntegrable.sectionNorm_fin (h : LayerIntegrable (μ ⊗ᵥ ν) G) :
    (∫ₗ sectionNorm ν G ∂μ) ≠ ⊤ := by
  rw [sectionNorm, layerIntegral_innerIntegral]
  exact h

theorem LayerIntegrable.exceptional_null (h : LayerIntegrable (μ ⊗ᵥ ν) G) :
    μ.outerSub (infiniteLocus (sectionNorm ν G)) = 0 :=
  outerSub_infiniteLocus μ h.sectionNorm_fin

/-- At a point, failure of integrability means passing every integer test. -/
theorem not_integrable_slice_iff (x : Point X) :
    ¬ LayerIntegrable ν (C.pullback (slice x) G) ↔ ∀ n : ℕ, x ((sectionNorm ν G).above n) := by
  rw [LayerIntegrable, abs_pullback, not_not]
  simp only [sectionNorm, innerIntegral_above_iff x ν _ (Nat.cast_nonneg _),
    Rat.cast_natCast, ENNReal.ofReal_natCast]
  constructor
  · intro h n
    rw [h]
    exact lt_top_iff_ne_top.mpr (ENNReal.natCast_ne_top n)
  · intro h
    exact top_unique (ENNReal.iSup_natCast.ge.trans (iSup_le fun n => (h n).le))

/-- On Ran(μ) a single bound on the section norm controls both summands. -/
theorem sectionNorm_random [IsFiniteValuation μ] (fit : SigmaSublocale.IsFitted X)
    (h : LayerIntegrable (μ ⊗ᵥ ν) G) :
    (sectionNorm ν G).pullback (SigmaSublocale.Quotient.mkHom (Random.ran μ)) =
      (h.parts.inner.pos + h.parts.inner.neg).pullback
        (SigmaSublocale.Quotient.mkHom (Random.ran μ)) := by
  rw [sectionNorm, abs_toLower]
  exact innerIntegral_add_random fit h.parts

end
end LocaleLean.Integration
