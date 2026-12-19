/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.FubiniContinuous

/-! # Addition of signed classes and of their section integrals -/

open scoped LocaleIntegral ENNReal
namespace LocaleLean.Integration
open LowerFunction SigmaValuation
noncomputable section
universe u
variable {X Y : Type u} [SigmaFrame X] [SigmaFrame Y]
open Reals SigmaFrame
variable {μ : SigmaValuation X} {ν : SigmaValuation Y}

namespace IntegrablePair

def add (p q : IntegrablePair μ) : IntegrablePair μ where
  pos := p.pos + q.pos
  neg := p.neg + q.neg
  pos_fin := by
    rw [layerIntegral_add]
    exact ENNReal.add_ne_top.mpr ⟨p.pos_fin, q.pos_fin⟩
  neg_fin := by
    rw [layerIntegral_add]
    exact ENNReal.add_ne_top.mpr ⟨p.neg_fin, q.neg_fin⟩

theorem integralOn_add (p q : IntegrablePair μ) (U : X) :
    (p.add q).integralOn U = p.integralOn U + q.integralOn U := by
  simp only [integralOn, add, layerValuation_add,
    ENNReal.toReal_add (p.pos_fin_on U) (q.pos_fin_on U),
    ENNReal.toReal_add (p.neg_fin_on U) (q.neg_fin_on U)]
  ring

def opposite (p : IntegrablePair μ) : IntegrablePair μ := ⟨p.neg, p.pos, p.neg_fin, p.pos_fin⟩

theorem integralOn_opposite (p : IntegrablePair μ) (U : X) :
    p.opposite.integralOn U = -p.integralOn U := (neg_sub _ _).symm

end IntegrablePair

namespace SignedLayer

instance : Zero (SignedLayer μ) :=
  ⟨mk ⟨0, 0, by simp, by simp⟩⟩

instance : Add (SignedLayer μ) where
  add := Quotient.lift₂ (fun p q : IntegrablePair μ => mk (p.add q)) (by
    intro p q r s hp hq
    apply (mk_eq_iff _ _).mpr
    funext U
    rw [IntegrablePair.integralOn_add, IntegrablePair.integralOn_add, congrFun hp U, congrFun hq U])

instance : Neg (SignedLayer μ) where
  neg := Quotient.lift (fun p : IntegrablePair μ => mk p.opposite) (by
    intro p q h
    apply (mk_eq_iff _ _).mpr
    funext U
    rw [IntegrablePair.integralOn_opposite, IntegrablePair.integralOn_opposite, congrFun h U])

@[simp] theorem integralOn_zero (U : X) : (0 : SignedLayer μ).integralOn U = 0 :=
  sub_self _

@[simp] theorem integralOn_add (f g : SignedLayer μ) (U : X) :
    (f + g).integralOn U = f.integralOn U + g.integralOn U := by
  induction f using Quotient.inductionOn with
  | _ p =>
    induction g using Quotient.inductionOn with
    | _ q => exact p.integralOn_add q U

@[simp] theorem integralOn_neg (f : SignedLayer μ) (U : X) :
    (-f).integralOn U = -f.integralOn U := by
  induction f using Quotient.inductionOn with
  | _ p => exact p.integralOn_opposite U

instance : AddCommGroup (SignedLayer μ) where
  add_assoc _ _ _ := by ext; simp only [integralOn_add, add_assoc]
  add_comm _ _ := by ext; simp only [integralOn_add, add_comm]
  zero_add _ := by ext; simp
  add_zero _ := by ext; simp
  neg_add_cancel _ := by ext; simp
  nsmul := nsmulRec
  zsmul := zsmulRec

@[simp] theorem integral_add (f g : SignedLayer μ) :
    (f + g).integral = f.integral + g.integral := integralOn_add _ _ ⊤

@[simp] theorem integral_neg (f : SignedLayer μ) : (-f).integral = -f.integral := integralOn_neg _ ⊤

variable [DecidableEq X] [DecidableEq Y]

@[simp] theorem inner_add (f g : SignedLayer (μ ⊗ᵥ ν)) : (f + g).inner = f.inner + g.inner := by
  ext U
  simp only [integralOn_inner, integralOn_add]

@[simp] theorem inner_neg (f : SignedLayer (μ ⊗ᵥ ν)) : (-f).inner = -f.inner := by
  ext U
  simp only [integralOn_inner, integralOn_neg]

end SignedLayer

variable {F G : C X}

theorem LayerIntegrable.add (hf : LayerIntegrable μ F) (hg : LayerIntegrable μ G) :
    LayerIntegrable μ (F + G) := by
  have h : (NonnegFunction.abs (F + G)).toLower ≤
      ((NonnegFunction.abs F).add (NonnegFunction.abs G)).toLower :=
    NonnegFunction.toLower_le_iff.mpr (C.abs_add_AnLE' F G)
  apply ne_top_of_le_ne_top _ (layerIntegral_mono μ h)
  rw [NonnegFunction.toLower_add, layerIntegral_add]
  exact ENNReal.add_ne_top.mpr ⟨hf, hg⟩

theorem LayerIntegrable.parts_add (hf : LayerIntegrable μ F) (hg : LayerIntegrable μ G) :
    SignedLayer.mk (hf.add hg).parts = SignedLayer.mk hf.parts + SignedLayer.mk hg.parts := by
  change SignedLayer.mk _ = SignedLayer.mk (hf.parts.add hg.parts)
  rw [SignedLayer.mk_eq_iff, IntegrablePair.integralOn_eq_iff]
  have e : (NonnegFunction.posPart (F + G)).add
      ((NonnegFunction.negPart F).add (NonnegFunction.negPart G)) =
      ((NonnegFunction.posPart F).add (NonnegFunction.posPart G)).add
        (NonnegFunction.negPart (F + G)) := by
    apply NonnegFunction.ext
    change C.posPart (F + G) + (C.negPart F + C.negPart G) =
      C.posPart F + C.posPart G + C.negPart (F + G)
    have h₁ : F = C.posPart F - C.negPart F := C.self_eq_posPart_sub_negPart F
    have h₂ : G = C.posPart G - C.negPart G := C.self_eq_posPart_sub_negPart G
    have h₃ : F + G = C.posPart (F + G) - C.negPart (F + G) :=
      C.self_eq_posPart_sub_negPart _
    linear_combination h₁ + h₂ - h₃
  have h := congrArg NonnegFunction.toLower e
  simp only [NonnegFunction.toLower_add] at h
  exact congrArg (fun k => k •ₗ μ) h

theorem signedLayerIntegral_add (hf : LayerIntegrable μ F) (hg : LayerIntegrable μ G) :
    signedLayerIntegral μ (F + G) (hf.add hg) =
      signedLayerIntegral μ F hf + signedLayerIntegral μ G hg := by
  simp only [signedLayerIntegral, hf.parts_add hg, SignedLayer.integral_add]

theorem signedInnerIntegral_add [DecidableEq X] [DecidableEq Y]
    {P Q : C (X ⊗σ Y)} (hp : LayerIntegrable (μ ⊗ᵥ ν) P) (hq : LayerIntegrable (μ ⊗ᵥ ν) Q) :
    signedInnerIntegral (hp.add hq) = signedInnerIntegral hp + signedInnerIntegral hq := by
  rw [signedInnerIntegral, ← SignedLayer.inner_mk, hp.parts_add hq, SignedLayer.inner_add]
  rfl

end
end LocaleLean.Integration
