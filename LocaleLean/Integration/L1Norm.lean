/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.SignedLayerAdd
import Mathlib.Analysis.Normed.Group.Completeness

/-! # The intrinsic L¹ norm of a signed class

Minimize total receipts plus total losses over all presentations. The
infimum need not be attained. Testing on each open proves separation.
-/

open scoped LocaleIntegral ENNReal
namespace LocaleLean.Integration
open LowerFunction SigmaValuation
noncomputable section
universe u
variable {X Y : Type u} [SigmaFrame X] [SigmaFrame Y]
  {μ : SigmaValuation X} {ν : SigmaValuation Y}

namespace IntegrablePair

def cost (p : IntegrablePair μ) : ℝ≥0∞ := (∫ₗ p.pos ∂μ) + (∫ₗ p.neg ∂μ)

theorem cost_ne_top (p : IntegrablePair μ) : p.cost ≠ ⊤ :=
  ENNReal.add_ne_top.mpr ⟨p.pos_fin, p.neg_fin⟩

theorem cost_add (p q : IntegrablePair μ) : (p.add q).cost = p.cost + q.cost := by
  simp only [cost, add, layerIntegral_add]
  ac_rfl

theorem integralOn_bound (p : IntegrablePair μ) (U : X) :
    ENNReal.ofReal |p.integralOn U| ≤ p.cost := by
  have le (f : 𝓛₊ X) (h : (∫ₗ f ∂μ) ≠ ⊤) :
      ((f •ₗ μ) U).toReal ≤ (∫ₗ f ∂μ).toReal :=
    ENNReal.toReal_mono h (by simpa only [layerValuation_top] using (f •ₗ μ).le_map_top U)
  apply ENNReal.ofReal_le_of_le_toReal
  rw [cost, ENNReal.toReal_add p.pos_fin p.neg_fin, integralOn]
  exact (abs_sub _ _).trans (by
    rw [abs_of_nonneg ENNReal.toReal_nonneg, abs_of_nonneg ENNReal.toReal_nonneg]
    exact add_le_add (le _ p.pos_fin) (le _ p.neg_fin))

end IntegrablePair

namespace SignedLayer

def variation (s : SignedLayer μ) : ℝ≥0∞ :=
  ⨅ (p : IntegrablePair μ) (_ : mk p = s), p.cost

theorem variation_le {s : SignedLayer μ} (p : IntegrablePair μ) (e : mk p = s) :
    s.variation ≤ p.cost := iInf₂_le p e

theorem variation_ne_top (s : SignedLayer μ) : s.variation ≠ ⊤ := by
  induction s using Quotient.inductionOn with
  | _ p => exact ne_top_of_le_ne_top p.cost_ne_top (variation_le p rfl)

theorem exists_cost_lt (s : SignedLayer μ) {r : ℝ≥0∞} (h : s.variation < r) :
    ∃ p : IntegrablePair μ, mk p = s ∧ p.cost < r := by
  simpa only [variation, iInf_lt_iff, exists_prop] using h

theorem integralOn_le_variation (s : SignedLayer μ) (U : X) :
    ENNReal.ofReal |s.integralOn U| ≤ s.variation := by
  refine le_iInf₂ fun p hp => ?_
  rw [← hp, integralOn_mk]
  exact p.integralOn_bound U

@[simp] theorem variation_zero : (0 : SignedLayer μ).variation = 0 := by
  apply bot_unique
  refine (variation_le (μ := μ) ⟨0, 0, by simp, by simp⟩ rfl).trans ?_
  simp [IntegrablePair.cost]

theorem variation_neg_le (s : SignedLayer μ) : (-s).variation ≤ s.variation := by
  refine le_iInf₂ fun p hp => ?_
  rw [← hp]
  exact (variation_le p.opposite rfl).trans (add_comm _ _).le

@[simp] theorem variation_neg (s : SignedLayer μ) : (-s).variation = s.variation :=
  le_antisymm (variation_neg_le s) (by simpa using variation_neg_le (-s))

theorem variation_add_le (s t : SignedLayer μ) :
    (s + t).variation ≤ s.variation + t.variation := by
  refine ENNReal.le_iInf₂_add_iInf₂ fun p hp q hq => ?_
  rw [← hp, ← hq, ← p.cost_add q]
  exact variation_le (p.add q) rfl

theorem variation_eq_zero {s : SignedLayer μ} (h : s.variation = 0) : s = 0 := by
  ext U
  have e := s.integralOn_le_variation U
  rw [h, nonpos_iff_eq_zero, ENNReal.ofReal_eq_zero, abs_nonpos_iff] at e
  exact e.trans (integralOn_zero U).symm

instance : NormedAddCommGroup (SignedLayer μ) :=
  AddGroupNorm.toNormedAddCommGroup
    { toFun := fun s => s.variation.toReal
      map_zero' := by simp
      neg' := by simp
      add_le' := fun s t => (ENNReal.toReal_mono
        (ENNReal.add_ne_top.mpr ⟨s.variation_ne_top, t.variation_ne_top⟩)
        (variation_add_le s t)).trans (ENNReal.toReal_add s.variation_ne_top t.variation_ne_top).le
      eq_zero_of_map_eq_zero' := fun s h =>
        variation_eq_zero
          (((ENNReal.toReal_eq_zero_iff _).mp h).resolve_right s.variation_ne_top) }

theorem norm_eq (s : SignedLayer μ) : ‖s‖ = s.variation.toReal := rfl

@[simp] theorem ofReal_norm (s : SignedLayer μ) : ENNReal.ofReal ‖s‖ = s.variation :=
  ENNReal.ofReal_toReal s.variation_ne_top

theorem abs_integralOn_le_norm (s : SignedLayer μ) (U : X) : |s.integralOn U| ≤ ‖s‖ := by
  rw [← ENNReal.ofReal_le_ofReal_iff (norm_nonneg s), ofReal_norm]
  exact s.integralOn_le_variation U

theorem norm_mk_le (p : IntegrablePair μ) : ‖mk p‖ ≤ p.cost.toReal :=
  ENNReal.toReal_mono p.cost_ne_top (variation_le p rfl)

open SigmaFrame
variable [DecidableEq X] [DecidableEq Y]

theorem variation_inner_le (s : SignedLayer (μ ⊗ᵥ ν)) : s.inner.variation ≤ s.variation := by
  refine le_iInf₂ fun p hp => ?_
  rw [← hp, inner_mk]
  refine (variation_le p.inner rfl).trans ?_
  simp only [IntegrablePair.cost, IntegrablePair.inner, layerIntegral_innerIntegral, le_refl]

theorem norm_inner_le (s : SignedLayer (μ ⊗ᵥ ν)) : ‖s.inner‖ ≤ ‖s‖ :=
  ENNReal.toReal_mono s.variation_ne_top s.variation_inner_le

end SignedLayer
end
end LocaleLean.Integration
