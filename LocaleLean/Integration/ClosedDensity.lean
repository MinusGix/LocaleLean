/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.SignedLayerAdd

/-! # A positive valuation which needs a signed density

The bet "pay one unless U occurs" has value μ(V) - μ(U ⊓ V) on every
open V. This is a valuation dominated by μ. For finite faithful μ it has
a nonnegative lower density exactly when U has an open complement.
-/

open scoped LocaleIntegral ENNReal
open SigmaCompleteLattice
noncomputable section
variable {X : Type*} [SigmaFrame X]

namespace SigmaValuation
variable (μ : SigmaValuation X) [IsFiniteValuation μ] (U : X)

/-- The part of μ on the closed complement of U, evaluated on ambient opens. -/
def restrictClosed : SigmaValuation X where
  toFun V := μ (U ⊔ V) - μ U
  map_bot' := by simp
  monotone' _ _ h := tsub_le_tsub_right (μ.mono (sup_le_sup_left h U)) _
  modular' V W := by
    have cancel (A B : X) :
        (μ (U ⊔ A) - μ U + (μ (U ⊔ B) - μ U)) + (μ U + μ U) =
          μ (U ⊔ A) + μ (U ⊔ B) := by
      rw [add_add_add_comm, tsub_add_cancel_of_le (μ.mono le_sup_left),
        tsub_add_cancel_of_le (μ.mono le_sup_left)]
    apply (ENNReal.add_left_inj (ENNReal.add_ne_top.mpr
      ⟨μ.measure_ne_top U, μ.measure_ne_top U⟩)).mp
    rw [cancel, cancel, μ.modular, ← sup_inf_left, sup_sup_sup_comm, sup_idem]
  σcontinuous' f hf := by
    have h : Monotone (fun n => U ⊔ f n) := fun _ _ e => sup_le_sup_left (hf e) U
    rw [sup_σSup_eq, μ.σcontinuous h, ENNReal.iSup_sub]

theorem restrictClosed_add (V : X) :
    μ.restrictClosed U V + μ (U ⊓ V) = μ V := by
  change μ (U ⊔ V) - μ U + μ (U ⊓ V) = μ V
  apply (ENNReal.add_right_inj (μ.measure_ne_top U)).mp
  rw [← add_assoc, add_tsub_cancel_of_le (μ.mono le_sup_left), ← μ.modular]

theorem restrictClosed_apply (V : X) :
    μ.restrictClosed U V = μ V - μ (U ⊓ V) :=
  (ENNReal.sub_eq_of_eq_add (μ.measure_ne_top _) (μ.restrictClosed_add U V).symm).symm

theorem restrictClosed_le (V : X) : μ.restrictClosed U V ≤ μ V := by
  rw [restrictClosed_apply]
  exact tsub_le_self

end SigmaValuation

namespace LocaleLean.Integration
open SigmaValuation LowerFunction
variable (μ : SigmaValuation X) [IsFiniteValuation μ] (U : X)

/-- A closed event always has a signed indicator. -/
def closedIndicator : SignedLayer μ :=
  .mk ⟨𝟙ₒ ⊤, 𝟙ₒ U, by rw [layerIntegral_indicator]; exact μ.measure_ne_top _,
    by rw [layerIntegral_indicator]; exact μ.measure_ne_top _⟩

theorem closedIndicator_integralOn (V : X) :
    (closedIndicator μ U).integralOn V = (μ.restrictClosed U V).toReal := by
  rw [closedIndicator, SignedLayer.integralOn_mk, IntegrablePair.integralOn,
    layerValuation_indicator, layerValuation_indicator, restrict_apply, restrict_apply,
    top_inf_eq, restrictClosed_apply, ENNReal.toReal_sub_of_le (μ.mono inf_le_right)
      (μ.measure_ne_top _)]

/-- An open complement can be extracted from the cuts at zero and one. -/
theorem restrictClosed_density_iff (hμ : Random.IsFaithful μ) :
    (∃ f : 𝓛₊ X, f •ₗ μ = μ.restrictClosed U) ↔ ∃ V : X, IsCompl U V := by
  constructor
  · rintro ⟨f, hf⟩
    have eq : (f + 𝟙ₒ U) •ₗ μ = (𝟙ₒ ⊤) •ₗ μ := by
      apply SigmaValuation.ext
      intro V
      rw [layerValuation_add, hf, layerValuation_indicator, layerValuation_indicator,
        restrict_apply, restrict_apply, top_inf_eq, restrictClosed_add]
    have e := eq_of_layerValuation_eq μ hμ (by
      rw [layerIntegral_indicator]; exact μ.measure_ne_top _) eq.symm
    have cut (q : ℚ) := congrArg (fun g : 𝓛₊ X => g.above q) e
    have a := cut 0
    have b := cut 1
    change (𝟙ₒ (⊤ : X)).above 0 = (f + step 1 U).above 0 at a
    change (𝟙ₒ (⊤ : X)).above 1 = (f + step 1 U).above 1 at b
    rw [indicator_above_zero, add_step_above, f.negative (0 - 1) (by norm_num), inf_top_eq] at a
    rw [indicator_above, add_step_above, sub_self] at b
    norm_num at b
    exact ⟨f.above 0, disjoint_iff.mpr (bot_unique (le_sup_right.trans b.ge)),
      codisjoint_iff.mpr (by rw [sup_comm, ← a])⟩
  · rintro ⟨V, h⟩
    refine ⟨𝟙ₒ V, ?_⟩
    rw [layerValuation_indicator]
    apply SigmaValuation.ext
    intro W
    rw [restrict_apply]
    apply (ENNReal.add_left_inj (μ.measure_ne_top (U ⊓ W))).mp
    rw [restrictClosed_add, ← μ.map_sup_of_Disjoint (h.symm.disjoint.mono
      inf_le_left inf_le_left), ← inf_sup_right, h.symm.sup_eq_top, top_inf_eq]

/-- In the absence of a complement, every presentation of the closed
indicator needs a strictly positive integral in its negative account. -/
theorem closedIndicator_loss_pos (hμ : Random.IsFaithful μ)
    (hc : ¬ ∃ V : X, IsCompl U V) (p : IntegrablePair μ)
    (hp : SignedLayer.mk p = closedIndicator μ U) : 0 < ∫ₗ p.neg ∂μ := by
  by_contra! hz
  apply hc
  apply (restrictClosed_density_iff μ U hμ).mp
  refine ⟨p.pos, SigmaValuation.ext fun V => ?_⟩
  have zero : (p.neg •ₗ μ) V = 0 := by
    apply bot_unique
    exact ((p.neg •ₗ μ).le_map_top V).trans (by rw [layerValuation_top]; exact hz)
  have he := closedIndicator_integralOn μ U V
  rw [← hp, SignedLayer.integralOn_mk, IntegrablePair.integralOn, zero,
    ENNReal.toReal_zero, sub_zero] at he
  exact (ENNReal.toReal_eq_toReal_iff' (p.pos_fin_on V)
    (ne_top_of_le_ne_top (μ.measure_ne_top V) (μ.restrictClosed_le U V))).mp he

/-- Pre-cancel progressively larger clopen pieces of U. The loss can
be made arbitrarily small, even when the preceding theorem rules out zero. -/
theorem closedIndicator_small_loss (C : ℕ → Clopen X)
    (he : σSup (fun n => (C n).elt) = U) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ p : IntegrablePair μ, SignedLayer.mk p = closedIndicator μ U ∧ (∫ₗ p.neg ∂μ) < ε ∧
      (∃ V, p.pos = 𝟙ₒ V) ∧ (∃ W, p.neg = 𝟙ₒ W) := by
  let s := fun n => (C n).elt
  have exhaust : μ U = ⨆ n, μ (partialSup s n) := by
    rw [← μ.σcontinuous (partialSup_mono s), ← σSup_eq_σSup_partialSup, he]
  have near : μ U < (⨆ n, μ (partialSup s n)) + ε :=
    by rw [← exhaust]; exact ENNReal.lt_add_right (μ.measure_ne_top U) hε.ne'
  rw [ENNReal.iSup_add, lt_iSup_iff] at near
  obtain ⟨n, hn⟩ := near
  have hc (k : ℕ) : ∃ D, IsCompl (partialSup s k) D := by
    induction k with
    | zero => exact ⟨⊤, by rw [partialSup_zero]; exact isCompl_bot_top⟩
    | succ k ih =>
      obtain ⟨D, h⟩ := ih
      rw [partialSup_succ]
      exact ⟨_, (C k).isCompl'.sup_inf h⟩
  obtain ⟨D, hD⟩ := hc n
  have le : partialSup s n ≤ U := (partialSup_le_σSup s n).trans he.le
  have cover : D ⊔ U = ⊤ := top_unique (hD.symm.sup_eq_top.ge.trans (sup_le_sup_left le D))
  refine ⟨⟨𝟙ₒ D, 𝟙ₒ (D ⊓ U), by rw [layerIntegral_indicator]; exact μ.measure_ne_top _,
    by rw [layerIntegral_indicator]; exact μ.measure_ne_top _⟩, ?_, ?_, ⟨D, rfl⟩, ⟨D ⊓ U, rfl⟩⟩
  · rw [closedIndicator, SignedLayer.mk_eq_iff, IntegrablePair.integralOn_eq_iff]
    apply SigmaValuation.ext
    intro W
    simp only [layerValuation_add, layerValuation_indicator, restrict_apply]
    rw [μ.modular, ← inf_sup_right, cover, inf_inf_inf_comm, inf_idem]
  · change (∫ₗ 𝟙ₒ (D ⊓ U) ∂μ) < ε
    rw [layerIntegral_indicator]
    have e : partialSup s n ⊔ D ⊓ U = U := by
      rw [sup_inf_left, hD.sup_eq_top, top_inf_eq, sup_eq_right.mpr le]
    have sum := μ.map_sup_of_Disjoint (hD.disjoint.mono_right (inf_le_left (b := U)))
    rw [e] at sum
    rw [sum] at hn
    exact lt_of_not_ge fun h => hn.not_ge (add_le_add le_rfl h)

end LocaleLean.Integration
end
