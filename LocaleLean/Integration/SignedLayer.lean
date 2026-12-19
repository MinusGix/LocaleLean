/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.LayerFinite

/-! # Integrable signed differences

Keep two integrable lower functions until both scalar integrals are finite.
Identify representatives whose signed integrals agree on every open. For a
finite valuation on a fitted σ-frame this means exactly that their cross
sums agree on the random quotient.
-/

open scoped LocaleIntegral ENNReal
namespace LocaleLean.Integration
open LowerFunction SigmaValuation
noncomputable section
universe u
variable {X Y : Type u} [SigmaFrame X] [SigmaFrame Y]

/-- A signed representative. The two summands need not be disjoint. -/
@[ext] structure IntegrablePair (μ : SigmaValuation X) where
  pos : 𝓛₊ X
  neg : 𝓛₊ X
  pos_fin : (∫ₗ pos ∂μ) ≠ ⊤
  neg_fin : (∫ₗ neg ∂μ) ≠ ⊤

namespace IntegrablePair
variable {μ : SigmaValuation X} (f g : IntegrablePair μ)

theorem sum_fin : (∫ₗ f.pos + f.neg ∂μ) ≠ ⊤ := by
  rw [layerIntegral_add]
  exact ENNReal.add_ne_top.mpr ⟨f.pos_fin, f.neg_fin⟩

/-- Outside a null sublocale, both pieces are bounded together. -/
theorem exceptional_null : μ.outerSub (infiniteLocus (f.pos + f.neg)) = 0 :=
  outerSub_infiniteLocus μ f.sum_fin

theorem random_cover [IsFiniteValuation μ] (fit : SigmaSublocale.IsFitted X) :
    SigmaSublocale.iSup (boundedPatch ((f.pos + f.neg).pullback
      (SigmaSublocale.Quotient.mkHom (Random.ran μ)))) = ⊤ :=
  random_boundedPatch_cover μ fit f.sum_fin

theorem pos_fin_on (U : X) : (f.pos •ₗ μ) U ≠ ⊤ :=
  ne_top_of_le_ne_top (by rw [layerValuation_top]; exact f.pos_fin)
    ((f.pos •ₗ μ).le_map_top U)

theorem neg_fin_on (U : X) : (f.neg •ₗ μ) U ≠ ⊤ :=
  ne_top_of_le_ne_top (by rw [layerValuation_top]; exact f.neg_fin)
    ((f.neg •ₗ μ).le_map_top U)

/-- Subtraction takes place in ℝ, after integration. -/
def integralOn (U : X) : ℝ := ((f.pos •ₗ μ) U).toReal - ((f.neg •ₗ μ) U).toReal

theorem integralOn_top :
    f.integralOn ⊤ = (∫ₗ f.pos ∂μ).toReal - (∫ₗ f.neg ∂μ).toReal := by
  rw [integralOn, layerValuation_top, layerValuation_top]

theorem integralOn_eq_iff :
    f.integralOn = g.integralOn ↔ (f.pos + g.neg) •ₗ μ = (g.pos + f.neg) •ₗ μ := by
  rw [funext_iff, DFunLike.ext_iff]
  apply forall_congr'
  intro U
  rw [integralOn, integralOn, layerValuation_add, layerValuation_add,
    ← ENNReal.toReal_eq_toReal_iff' (ENNReal.add_ne_top.mpr ⟨f.pos_fin_on U, g.neg_fin_on U⟩)
      (ENNReal.add_ne_top.mpr ⟨g.pos_fin_on U, f.neg_fin_on U⟩),
    ENNReal.toReal_add (f.pos_fin_on U) (g.neg_fin_on U),
    ENNReal.toReal_add (g.pos_fin_on U) (f.neg_fin_on U)]
  constructor <;> intro h <;> linarith

/-- Under a faithful valuation, integrable summands can be cancelled in a
cross sum, even though lower functions in general allow infinite values. -/
theorem integralOn_eq_iff_faithful [IsFiniteValuation μ] (hμ : Random.IsFaithful μ) :
    f.integralOn = g.integralOn ↔ f.pos + g.neg = g.pos + f.neg := by
  rw [integralOn_eq_iff]
  exact ⟨eq_of_layerValuation_eq μ hμ (by
    rw [layerIntegral_add]; exact ENNReal.add_ne_top.mpr ⟨f.pos_fin, g.neg_fin⟩),
    fun h => congrArg (fun k => k •ₗ μ) h⟩

/-- Move both summands along a measure-preserving map. -/
def pullback {ν : SigmaValuation Y} (h : X →σ Y) (hm : ∀ U, ν (h U) = μ U) :
    IntegrablePair ν where
  pos := f.pos.pullback h
  neg := f.neg.pullback h
  pos_fin := by rw [layerIntegral_pullback μ ν h hm]; exact f.pos_fin
  neg_fin := by rw [layerIntegral_pullback μ ν h hm]; exact f.neg_fin

theorem integralOn_pullback {ν : SigmaValuation Y} (h : X →σ Y) (hm : ∀ U, ν (h U) = μ U)
    (U : X) : (f.pullback h hm).integralOn (h U) = f.integralOn U := by
  simp only [integralOn, pullback, layerValuation_pullback μ ν h hm]

/-- Equality of integrals on opens is a congruence for signed differences. -/
def setoid (μ : SigmaValuation X) : Setoid (IntegrablePair μ) :=
  Setoid.ker integralOn

end IntegrablePair

/-- Signed integrable functions modulo agreement of their integrals on opens. -/
def SignedLayer (μ : SigmaValuation X) := Quotient (IntegrablePair.setoid μ)

namespace SignedLayer
variable {μ : SigmaValuation X}

def mk (f : IntegrablePair μ) : SignedLayer μ := Quotient.mk _ f

def integralOn (f : SignedLayer μ) (U : X) : ℝ :=
  Quotient.lift (fun p : IntegrablePair μ => p.integralOn U)
    (fun _ _ e => congrFun e U) f

def integral (f : SignedLayer μ) : ℝ := f.integralOn ⊤

@[simp] theorem integralOn_mk (p : IntegrablePair μ) (U : X) :
    (mk p).integralOn U = p.integralOn U := rfl

theorem integral_mk (p : IntegrablePair μ) :
    (mk p).integral = (∫ₗ p.pos ∂μ).toReal - (∫ₗ p.neg ∂μ).toReal := p.integralOn_top

theorem mk_eq_iff (p q : IntegrablePair μ) : mk p = mk q ↔ p.integralOn = q.integralOn :=
  Quotient.eq

@[ext] theorem ext {f g : SignedLayer μ} (h : ∀ U, f.integralOn U = g.integralOn U) : f = g := by
  induction f using Quotient.inductionOn with
  | _ p =>
    induction g using Quotient.inductionOn with
    | _ q => exact (mk_eq_iff p q).mpr (funext h)

/-- On the random quotient the equivalence becomes an actual equality
of the cross sums of the two representatives. -/
theorem mk_eq_iff_random [IsFiniteValuation μ] (fit : SigmaSublocale.IsFitted X)
    (p q : IntegrablePair μ) :
    mk p = mk q ↔
      (p.pos + q.neg).pullback (SigmaSublocale.Quotient.mkHom (Random.ran μ)) =
      (q.pos + p.neg).pullback (SigmaSublocale.Quotient.mkHom (Random.ran μ)) := by
  rw [mk_eq_iff, IntegrablePair.integralOn_eq_iff]
  apply layerValuation_eq_iff_random μ fit
  rw [layerIntegral_add]
  exact ENNReal.add_ne_top.mpr ⟨p.pos_fin, q.neg_fin⟩

section Random
variable [IsFiniteValuation μ] (fit : SigmaSublocale.IsFitted X)

/-- Realize the signed class on the random quotient. -/
def toRandom (f : SignedLayer μ) : SignedLayer (Random.quotientValuation μ fit) :=
  Quotient.lift (fun p : IntegrablePair μ =>
    mk (p.pullback _ (Random.quotientValuation_mkHom μ fit))) (by
      intro p q h
      apply (mk_eq_iff _ _).mpr
      funext U
      induction U using SigmaSublocale.Quotient.inductionOn
      rename_i a
      exact (p.integralOn_pullback _ (Random.quotientValuation_mkHom μ fit) a).trans
        ((congrFun h a).trans
          (q.integralOn_pullback _ (Random.quotientValuation_mkHom μ fit) a).symm)
  ) f

@[simp] theorem integralOn_toRandom (f : SignedLayer μ) (U : X) :
    (f.toRandom fit).integralOn (SigmaSublocale.Quotient.mkHom (Random.ran μ) U) =
      f.integralOn U := by
  induction f using Quotient.inductionOn with
  | _ p => exact p.integralOn_pullback _ (Random.quotientValuation_mkHom μ fit) U

@[simp] theorem integral_toRandom (f : SignedLayer μ) :
    (f.toRandom fit).integral = f.integral := by
  simpa only [integral, SigmaFrameHom.map_top] using integralOn_toRandom fit f ⊤

theorem toRandom_injective : Function.Injective (toRandom (μ := μ) fit) := by
  intro f g h
  apply ext
  intro U
  rw [← integralOn_toRandom fit f U, ← integralOn_toRandom fit g U, h]

end Random
end SignedLayer
end
end LocaleLean.Integration
