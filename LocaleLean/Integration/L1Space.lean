/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.L1Complete
import LocaleLean.Integration.LayerDensity
import Mathlib.Analysis.Normed.Operator.Basic

/-! # Signed classes as a real Banach space

Multiplication by a constant lower function gives the positive scalar
action. Testing against opens descends it to classes and proves the
module laws. Integration over an open and partial integration are linear
contractions.
-/

scoped[LocaleIntegral] notation "L¹ₗ" => LocaleLean.Integration.SignedLayer

open scoped LocaleIntegral ENNReal
namespace LocaleLean.Integration
open LowerFunction SigmaValuation
noncomputable section
universe u
variable {X Y : Type u} [SigmaFrame X] [SigmaFrame Y]
  {μ : SigmaValuation X} {ν : SigmaValuation Y}

private def constantLower (r : ℝ) (hr : 0 ≤ r) : 𝓛₊ X where
  above q := if (q : ℝ) < r then ⊤ else ⊥
  negative q h := ite_eq_left ((show (q : ℝ) < 0 by exact_mod_cast h).trans_le hr)
  rounded q := by
    apply le_antisymm
    · split
      next h =>
        obtain ⟨a, ha, ha'⟩ := exists_rat_btwn h
        exact (ite_eq_left (α := X) (t := ⊤) (e := ⊥) ha').ge.trans
          (le_higher (fun b : ℚ => if (b : ℝ) < r then (⊤ : X) else ⊥)
            (show q < a by exact_mod_cast ha))
      · exact bot_le
    · apply higher_le
      intro a ha
      have lt : (q : ℝ) < a := by exact_mod_cast ha
      split
      next h => rw [ite_eq_left (lt.trans h)]
      · exact bot_le

private theorem scale_integral (ρ : SigmaValuation X) (f : 𝓛₊ X) (r : ℝ) (hr : 0 ≤ r) :
    (∫ₗ f * constantLower r hr ∂ρ) = ENNReal.ofReal r * ∫ₗ f ∂ρ := by
  rw [← layerIntegral_density, ← layerValuation_top ρ f]
  apply Horizontal.area_rectangle_ennreal
  intro q hq
  simp only [constantLower,
    ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by exact_mod_cast hq : (0 : ℝ) ≤ q)]
  split <;> simp

namespace IntegrablePair

def scale (p : IntegrablePair μ) (r : ℝ) (hr : 0 ≤ r) : IntegrablePair μ where
  pos := p.pos * constantLower r hr
  neg := p.neg * constantLower r hr
  pos_fin := by rw [scale_integral]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top p.pos_fin
  neg_fin := by rw [scale_integral]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top p.neg_fin

theorem integralOn_scale (p : IntegrablePair μ) (r : ℝ) (hr : 0 ≤ r) (U : X) :
    (p.scale r hr).integralOn U = r * p.integralOn U := by
  simp only [integralOn, scale, layerValuation_apply, scale_integral, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hr, mul_sub]

theorem cost_scale (p : IntegrablePair μ) (r : ℝ) (hr : 0 ≤ r) :
    (p.scale r hr).cost = ENNReal.ofReal r * p.cost := by
  simp only [cost, scale, scale_integral, mul_add]

end IntegrablePair

namespace SignedLayer

private theorem exists_scale (r : ℝ) (s : SignedLayer μ) :
    ∃ t : SignedLayer μ, ∀ U, t.integralOn U = r * s.integralOn U := by
  induction s using Quotient.inductionOn with
  | _ p =>
    rcases le_total 0 r with h | h
    · exact ⟨mk (p.scale r h), p.integralOn_scale r h⟩
    · refine ⟨-mk (p.scale (-r) (neg_nonneg.mpr h)), fun U => ?_⟩
      rw [integralOn_neg, integralOn_mk, IntegrablePair.integralOn_scale, neg_mul, neg_neg]
      rfl

instance : SMul ℝ (SignedLayer μ) := ⟨fun r s => (exists_scale r s).choose⟩

@[simp] theorem integralOn_smul (r : ℝ) (s : SignedLayer μ) (U : X) :
    (r • s).integralOn U = r * s.integralOn U := (exists_scale r s).choose_spec U

instance : Module ℝ (SignedLayer μ) where
  one_smul s := by ext; simp
  mul_smul r t s := by ext; simp [mul_assoc]
  smul_add r s t := by ext; simp [mul_add]
  smul_zero r := by ext; simp
  add_smul r t s := by ext; simp [add_mul]
  zero_smul s := by ext; simp

theorem variation_smul_le {r : ℝ} (hr : 0 < r) (s : SignedLayer μ) :
    (r • s).variation ≤ ENNReal.ofReal r * s.variation := by
  have h := (ENNReal.ofReal_pos.mpr hr).ne'
  unfold variation
  simp_rw [ENNReal.mul_iInf_of_ne h ENNReal.ofReal_ne_top]
  refine le_iInf₂ fun p hp => ?_
  rw [← p.cost_scale r hr.le]
  apply variation_le
  ext U
  rw [integralOn_mk, IntegrablePair.integralOn_scale, integralOn_smul, ← hp, integralOn_mk]

instance : NormedSpace ℝ (SignedLayer μ) where
  norm_smul_le r s := by
    have le {a : ℝ} (ha : 0 < a) : ‖a • s‖ ≤ a * ‖s‖ := by
      have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        s.variation_ne_top) (variation_smul_le ha s)
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal ha.le] at h
    rw [Real.norm_eq_abs]
    rcases lt_trichotomy r 0 with h | h | h
    · rw [abs_of_neg h]
      simpa only [neg_smul, norm_neg] using le (neg_pos.mpr h)
    · simp [h]
    · rw [abs_of_pos h]; exact le h

/-- Integrating over any open is a bounded linear observation. -/
def integralOnL (μ : SigmaValuation X) (U : X) : SignedLayer μ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun s => s.integralOn U
      map_add' := fun s t => integralOn_add s t U
      map_smul' := fun a s => integralOn_smul a s U }
    1 (fun s => by rw [one_mul, Real.norm_eq_abs]; exact s.abs_integralOn_le_norm U)

@[simp] theorem integralOnL_apply (s : SignedLayer μ) (U : X) :
    integralOnL μ U s = s.integralOn U := rfl

open SigmaFrame
variable [DecidableEq X] [DecidableEq Y]

@[simp] theorem inner_smul (r : ℝ) (s : SignedLayer (μ ⊗ᵥ ν)) :
    (r • s).inner = r • s.inner := by
  ext U
  simp only [integralOn_inner, integralOn_smul]

def innerL (μ : SigmaValuation X) (ν : SigmaValuation Y) :
    SignedLayer (μ ⊗ᵥ ν) →L[ℝ] SignedLayer μ :=
  LinearMap.mkContinuous
    { toFun := inner
      map_add' := inner_add
      map_smul' := inner_smul }
    1 (fun s => by rw [one_mul]; exact s.norm_inner_le)

@[simp] theorem innerL_apply (s : SignedLayer (μ ⊗ᵥ ν)) : innerL μ ν s = s.inner := rfl

end SignedLayer
end
end LocaleLean.Integration
