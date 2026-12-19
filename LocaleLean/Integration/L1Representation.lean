/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.L1Space
import LocaleLean.Integration.SignedRestriction
import Mathlib.Topology.MetricSpace.Completion

/-! # Representation of the completion of integrable rational clopen tables

Disjoint positive and negative supports certify optimality. Thus the
intrinsic norm on a continuous input is exactly the integral of its
absolute value. The clopen series theorem and completeness then identify
the separated completion with the space of signed classes.
-/

open scoped LocaleIntegral ENNReal Topology
namespace LocaleLean.Integration
open LowerFunction SigmaValuation Reals Filter
noncomputable section
variable {X : Type*} [SigmaFrame X] {μ : SigmaValuation X}

namespace IntegrablePair

theorem own_mass (f : 𝓛₊ X) :
    (f •ₗ μ) (f.above 0) = ∫ₗ f ∂μ := by
  rw [layerValuation_apply, ← layerIntegral_indicator_mul]
  congr 1
  ext q
  rcases lt_or_ge q 0 with h | h
  · rw [negative _ _ h, negative _ _ h]
  · rw [indicator_mul_above _ _ h, inf_eq_right.mpr (f.antitone h)]

theorem other_mass (f g : 𝓛₊ X) (hd : Disjoint (f.above 0) (g.above 0)) :
    (g •ₗ μ) (f.above 0) = 0 := by
  rw [layerValuation_apply, ← layerIntegral_indicator_mul]
  have e : 𝟙ₒ (f.above 0) * g = 0 := by
    ext q
    rcases lt_or_ge q 0 with h | h
    · rw [negative _ _ h, negative _ _ h]
    · rw [indicator_mul_above _ _ h, (hd.mono_right (g.antitone h)).eq_bot,
        zero_above, ite_eq_right (not_lt.mpr h)]
  rw [e, layerIntegral_zero]

private theorem account_le (p q : IntegrablePair μ)
    (hd : Disjoint (p.pos.above 0) (p.neg.above 0)) (he : p.integralOn = q.integralOn) :
    (∫ₗ p.pos ∂μ) ≤ ∫ₗ q.pos ∂μ := by
  have h := congrFun he (p.pos.above 0)
  rw [integralOn, own_mass, other_mass _ _ hd, ENNReal.toReal_zero, sub_zero, integralOn] at h
  rw [← ENNReal.toReal_le_toReal p.pos_fin q.pos_fin, h]
  refine (sub_le_self _ ENNReal.toReal_nonneg).trans (ENNReal.toReal_mono q.pos_fin ?_)
  simpa only [layerValuation_top] using (q.pos •ₗ μ).le_map_top (p.pos.above 0)

theorem variation_of_disjoint (p : IntegrablePair μ)
    (hd : Disjoint (p.pos.above 0) (p.neg.above 0)) :
    (SignedLayer.mk p).variation = p.cost := by
  refine le_antisymm (SignedLayer.variation_le p rfl) (le_iInf₂ fun q hq => ?_)
  have e := (SignedLayer.mk_eq_iff p q).mp hq.symm
  exact add_le_add (account_le p q hd e)
    (account_le p.opposite q.opposite hd.symm (by
      funext U; rw [integralOn_opposite, integralOn_opposite, e]))

end IntegrablePair

theorem LayerIntegrable.disjoint_parts {F : C X} (h : LayerIntegrable μ F) :
    Disjoint (h.parts.pos.above 0) (h.parts.neg.above 0) := by
  apply disjoint_iff.mpr
  change C.posPart F (upperRay 0) ⊓ C.negPart F (upperRay 0) = ⊥
  rw [← C.min_upperRay, C.min_posPart_negPart, C.ofReal_upperRay, propEmbed_apply]
  norm_num

namespace SignedLayer

theorem variation_parts {F : C X} (h : LayerIntegrable μ F) :
    (mk h.parts).variation = ∫ₗ (NonnegFunction.abs F).toLower ∂μ := by
  rw [abs_toLower, layerIntegral_add]
  apply IntegrablePair.variation_of_disjoint
  exact h.disjoint_parts

def ofSimple {F : C X} (h : SimpleIntegrable μ F) : SignedLayer μ := mk h.layerIntegrable.parts

theorem integralOn_ofSimple {F : C X} (h : SimpleIntegrable μ F) (U : X) :
    (ofSimple h).integralOn U = signedSimpleIntegral (μ.restrict U) F (h.restrict U) := by
  rw [ofSimple, integralOn_mk, IntegrablePair.integralOn, layerValuation_apply,
    layerValuation_apply, signedSimpleIntegral, ← layerIntegral_ofSimple, ← layerIntegral_ofSimple]
  rfl

theorem norm_ofSimple {F : C X} (h : SimpleIntegrable μ F) :
    ‖ofSimple h‖ = (simpleIntegral μ (C.abs F) h.isSimple.isNonnegSimple_abs).toReal := by
  rw [norm_eq, ofSimple, variation_parts, ← layerIntegral_ofSimple]
  rfl

theorem ofSimple_sub {F G : C X} (h : SimpleIntegrable μ F) (k : SimpleIntegrable μ G) :
    ofSimple (h.sub k) = ofSimple h - ofSimple k := by
  ext U
  rw [sub_eq_add_neg (ofSimple h), integralOn_add, integralOn_neg, integralOn_ofSimple,
    integralOn_ofSimple, integralOn_ofSimple,
    signedSimpleIntegral_sub _ (h.restrict U) (k.restrict U), sub_eq_add_neg]

theorem ofSimple_rat_smul {F : C X} (h : SimpleIntegrable μ F) (q : ℚ) :
    ofSimple (h.rat_smul q) = (q : ℝ) • ofSimple h := by
  ext U
  rw [integralOn_ofSimple, integralOn_smul, integralOn_ofSimple,
    signedSimpleIntegral_rat_smul _ (h.restrict U) q]

theorem dist_ofSimple {F G : C X} (h : SimpleIntegrable μ F) (k : SimpleIntegrable μ G) :
    dist (ofSimple h) (ofSimple k) =
      (simpleIntegral μ (C.abs (F - G)) (h.sub k).isSimple.isNonnegSimple_abs).toReal := by
  rw [dist_eq_norm, ← ofSimple_sub, norm_ofSimple]

/-- Tables modulo zero integral distance. -/
def tables (μ : SigmaValuation X) : AddSubgroup (SignedLayer μ) where
  carrier := {s | ∃ F : C X, ∃ h : SimpleIntegrable μ F, ofSimple h = s}
  zero_mem' := by
    refine ⟨0, SimpleIntegrable.zero μ, ?_⟩
    ext U
    rw [integralOn_ofSimple, signedSimpleIntegral_zero, integralOn_zero]
  add_mem' := by
    rintro _ _ ⟨F, h, rfl⟩ ⟨G, k, rfl⟩
    exact ⟨_, h.add k, h.layerIntegrable.parts_add k.layerIntegrable⟩
  neg_mem' := by
    rintro _ ⟨F, h, rfl⟩
    refine ⟨_, h.neg, ?_⟩
    ext U
    rw [integralOn_ofSimple, signedSimpleIntegral_neg, integralOn_neg, integralOn_ofSimple]

private theorem step_table {c : ℚ} (hc : 0 ≤ c) (S : Clopen X)
    (hf : (∫ₗ step c S.elt ∂μ) ≠ ⊤) :
    ∃ h : SimpleIntegrable μ ((c : ℝ) • S.χ), ∀ U,
      (ofSimple h).integralOn U = ((step c S.elt •ₗ μ) U).toReal := by
  have hn := (IsNonnegSimple.char S).rat_smul hc
  have h : SimpleIntegrable μ ((c : ℝ) • S.χ) := by
    rw [hn.integrable_iff, simpleIntegral_rat_smul _ (.char S) hc, simpleIntegral_char]
    rwa [layerIntegral_step] at hf
  refine ⟨h, fun U => ?_⟩
  rw [integralOn_ofSimple, signedSimpleIntegral_eq_nonneg _ _ hn,
    simpleIntegral_rat_smul _ (.char S) hc, simpleIntegral_char,
    layerValuation_apply, layerIntegral_step]

theorem dense_tables (μ : SigmaValuation X) (base : ClopenGenerated X) :
    Dense (tables μ : Set (SignedLayer μ)) := by
  intro s
  induction s using Quotient.inductionOn with
  | _ p =>
    obtain ⟨c, C, hc, he⟩ := ClopenSeries.exists_series base p.pos
    obtain ⟨d, D, hd, hf⟩ := ClopenSeries.exists_series base p.neg
    obtain ⟨a, ha, h⟩ := tendsto_series p (fun i => step (c i) (C i).elt)
      (fun i => step (d i) (D i).elt) he hf
    apply mem_closure_of_tendsto h
    refine Eventually.of_forall fun n => (tables μ).sum_mem fun i _ => ?_
    obtain ⟨hp, hn⟩ := ha i
    obtain ⟨u, hu⟩ := step_table (μ := μ) (hc i).le (C i) (by rw [← hp]; exact (a i).pos_fin)
    obtain ⟨v, hv⟩ := step_table (μ := μ) (hd i).le (D i) (by rw [← hn]; exact (a i).neg_fin)
    refine ⟨_, u.sub v, ?_⟩
    ext U
    rw [ofSimple_sub u v, sub_eq_add_neg, integralOn_add, integralOn_neg, hu, hv, integralOn_mk,
      IntegrablePair.integralOn, hp, hn, sub_eq_add_neg]

/-- Continuous observations are determined by their values on tables. -/
theorem ext_on_tables (base : ClopenGenerated X) {Z : Type*} [TopologicalSpace Z] [T2Space Z]
    {f g : SignedLayer μ → Z} (hf : Continuous f) (hg : Continuous g)
    (he : ∀ (F : C X) (h : SimpleIntegrable μ F), f (ofSimple h) = g (ofSimple h)) :
    f = g := by
  funext s
  apply closure_minimal (s := (tables μ : Set (SignedLayer μ))) _ (isClosed_eq hf hg)
    (dense_tables μ base s)
  rintro _ ⟨F, h, rfl⟩
  exact he F h

open UniformSpace

/-- The separated metric completion of rational clopen tables is L¹. -/
def completionEquiv (μ : SigmaValuation X) (base : ClopenGenerated X) :
    Completion (tables μ) ≃ᵢ SignedLayer μ := by
  let ι : tables μ → SignedLayer μ := Subtype.val
  have hi : Isometry ι := fun _ _ => rfl
  have iso := hi.completion_extension
  have surj : Function.Surjective (Completion.extension ι) := by
    intro s
    apply (iso.isClosedEmbedding.isClosed_range.closure_eq ▸
      (show s ∈ closure (Set.range (Completion.extension ι)) from ?_) :
      s ∈ Set.range (Completion.extension ι))
    apply closure_mono _ (dense_tables μ base s)
    intro t ht
    exact ⟨(↑(⟨t, ht⟩ : tables μ) : Completion (tables μ)),
      Completion.extension_coe hi.uniformContinuous _⟩
  exact ⟨Equiv.ofBijective _ ⟨iso.injective, surj⟩, iso⟩

@[simp] theorem completionEquiv_coe (μ : SigmaValuation X) (base : ClopenGenerated X)
    (p : tables μ) : completionEquiv μ base p = p.val :=
  Completion.extension_coe (show Isometry (Subtype.val : tables μ → SignedLayer μ) from
    fun _ _ => rfl).uniformContinuous p

end SignedLayer
end
end LocaleLean.Integration
