/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.SignedLayer
import LocaleLean.Integration.Tonelli

/-! # Pointfree signed Fubini

Integrate both components along Y. Localizing Tonelli to each open cylinder
proves that the resulting signed class is independent of the representation.
The general theorem does not require fittedness, finiteness of the base
valuations, or points. A second form uses the random quotients.
-/

open scoped LocaleIntegral ENNReal
namespace LocaleLean.Integration
open LowerFunction SigmaValuation
noncomputable section
universe u
variable {X Y : Type u} [SigmaFrame X] [SigmaFrame Y]
open SigmaFrame SigmaFrame.Tensor
variable [DecidableEq X] [DecidableEq Y]
  {μ : SigmaValuation X} {ν : SigmaValuation Y}

/-- Cutting the first factor down to U cuts the product down to a cylinder. -/
theorem prod_restrict_left (μ : SigmaValuation X) (ν : SigmaValuation Y) (U : X) :
    μ.restrict U ⊗ᵥ ν = (μ ⊗ᵥ ν).restrict (inl U) := by
  symm
  apply prod_unique
  intro a b
  rw [restrict_apply, restrict_apply, ← prod_tmul]
  congr 1
  rw [tmul_def, tmul_def, SigmaFrameHom.map_inf, inf_assoc]

theorem layerValuation_innerIntegral (μ : SigmaValuation X) (ν : SigmaValuation Y)
    (f : 𝓛₊ (X ⊗σ Y)) (U : X) :
    (innerIntegral ν f •ₗ μ) U = (f •ₗ (μ ⊗ᵥ ν)) (inl U) := by
  rw [layerValuation_apply, layerIntegral_innerIntegral, prod_restrict_left, layerValuation_apply]

/-- After restriction to Ran(μ), the sum of the two section integrals
agrees as a lower function with the section integral of the sum. -/
theorem innerIntegral_add_random [IsFiniteValuation μ] (fit : SigmaSublocale.IsFitted X)
    (p : IntegrablePair (μ ⊗ᵥ ν)) :
    (innerIntegral ν (p.pos + p.neg)).pullback (SigmaSublocale.Quotient.mkHom (Random.ran μ)) =
      (innerIntegral ν p.pos + innerIntegral ν p.neg).pullback
        (SigmaSublocale.Quotient.mkHom (Random.ran μ)) := by
  apply (layerValuation_eq_iff_random μ fit (by
    rw [layerIntegral_innerIntegral]; exact p.sum_fin)).mp
  apply SigmaValuation.ext
  intro U
  rw [layerValuation_innerIntegral, layerValuation_add, layerValuation_add,
    layerValuation_innerIntegral, layerValuation_innerIntegral]

namespace IntegrablePair
variable (p : IntegrablePair (μ ⊗ᵥ ν))

/-- Positive and negative section integrals are separately integrable. -/
def inner : IntegrablePair μ where
  pos := innerIntegral ν p.pos
  neg := innerIntegral ν p.neg
  pos_fin := by rw [layerIntegral_innerIntegral]; exact p.pos_fin
  neg_fin := by rw [layerIntegral_innerIntegral]; exact p.neg_fin

theorem integralOn_inner (U : X) : p.inner.integralOn U = p.integralOn (inl U) := by
  simp only [integralOn, inner, layerValuation_innerIntegral]

def flip : IntegrablePair (ν ⊗ᵥ μ) := p.pullback swap (μ.prod_swap ν)

theorem integralOn_flip (U : Y ⊗σ X) : p.flip.integralOn U = p.integralOn (swap U) := by
  simpa only [flip, swap_swap] using p.integralOn_pullback swap (μ.prod_swap ν) (swap U)

end IntegrablePair

namespace SignedLayer
variable (f : SignedLayer (μ ⊗ᵥ ν))

/-- The signed inner integral, well-defined modulo agreement on opens. -/
def inner : SignedLayer μ :=
  Quotient.lift (fun p : IntegrablePair (μ ⊗ᵥ ν) => mk p.inner) (by
    intro p q h
    apply (mk_eq_iff _ _).mpr
    funext U
    rw [p.integralOn_inner, q.integralOn_inner]
    exact congrFun h _) f

/-- Interchange factors. -/
def flip : SignedLayer (ν ⊗ᵥ μ) :=
  Quotient.lift (fun p : IntegrablePair (μ ⊗ᵥ ν) => mk p.flip) (by
    intro p q h
    apply (mk_eq_iff _ _).mpr
    funext U
    rw [p.integralOn_flip, q.integralOn_flip]
    exact congrFun h _) f

@[simp] theorem inner_mk (p : IntegrablePair (μ ⊗ᵥ ν)) : (mk p).inner = mk p.inner := rfl

@[simp] theorem flip_mk (p : IntegrablePair (μ ⊗ᵥ ν)) : (mk p).flip = mk p.flip := rfl

theorem integralOn_inner (U : X) : f.inner.integralOn U = f.integralOn (inl U) := by
  induction f using Quotient.inductionOn with
  | _ p => exact p.integralOn_inner U

theorem integralOn_flip (U : Y ⊗σ X) : f.flip.integralOn U = f.integralOn (swap U) := by
  induction f using Quotient.inductionOn with
  | _ p => exact p.integralOn_flip U

@[simp] theorem integral_inner : f.inner.integral = f.integral := by
  rw [integral, integralOn_inner, SigmaFrameHom.map_top, integral]

@[simp] theorem integral_flip : f.flip.integral = f.integral := by
  rw [integral, integralOn_flip, SigmaFrameHom.map_top, integral]

end SignedLayer

/-- Signed Fubini for differences of integrable lower functions. -/
theorem fubini (f : SignedLayer (μ ⊗ᵥ ν)) : f.inner.integral = f.flip.inner.integral := by
  rw [SignedLayer.integral_inner, SignedLayer.integral_inner, SignedLayer.integral_flip]

/-- Both orders can be integrated on the respective random quotients. -/
theorem fubini_random [IsFiniteValuation μ] [IsFiniteValuation ν]
    (hx : SigmaSublocale.IsFitted X) (hy : SigmaSublocale.IsFitted Y)
    (f : SignedLayer (μ ⊗ᵥ ν)) :
    (f.inner.toRandom hx).integral = (f.flip.inner.toRandom hy).integral := by
  rw [SignedLayer.integral_toRandom, SignedLayer.integral_toRandom, fubini]

end
end LocaleLean.Integration
