/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.L1Representation

/-! # Reading the norm from open tests

A single open can approximate the sign of a signed class in the
integral. This gives a formula for the norm involving no presentations.
-/

open scoped LocaleIntegral ENNReal
namespace LocaleLean.Integration.SignedLayer
open SigmaValuation Reals
noncomputable section
variable {X : Type*} [SigmaFrame X] {μ : SigmaValuation X}

theorem test_le_norm (s : SignedLayer μ) (U : X) :
    2 * s.integralOn U - s.integral ≤ ‖s‖ := by
  rw [← ENNReal.ofReal_le_ofReal_iff (norm_nonneg s), ofReal_norm]
  refine le_iInf₂ fun p hp => ?_
  apply ENNReal.ofReal_le_of_le_toReal
  have h : ((p.pos •ₗ μ) U).toReal ≤ (∫ₗ p.pos ∂μ).toReal :=
    ENNReal.toReal_mono p.pos_fin (by
      simpa only [layerValuation_top] using (p.pos •ₗ μ).le_map_top U)
  rw [← hp, integral_mk, integralOn_mk, IntegrablePair.integralOn, IntegrablePair.cost,
    ENNReal.toReal_add p.pos_fin p.neg_fin]
  linarith [show 0 ≤ ((p.neg •ₗ μ) U).toReal from ENNReal.toReal_nonneg]

theorem exact_test {F : C X} (h : LayerIntegrable μ F) :
    ∃ U : X, 2 * (mk h.parts).integralOn U - (mk h.parts).integral = ‖mk h.parts‖ := by
  have hd := h.disjoint_parts
  refine ⟨h.parts.pos.above 0, ?_⟩
  rw [integralOn_mk, IntegrablePair.integralOn, IntegrablePair.own_mass,
    IntegrablePair.other_mass _ _ hd, ENNReal.toReal_zero, integral_mk, norm_eq,
    h.parts.variation_of_disjoint hd, IntegrablePair.cost,
    ENNReal.toReal_add h.parts.pos_fin h.parts.neg_fin]
  ring

theorem norm_le_of_tests (base : ClopenGenerated X) (s : SignedLayer μ) {b : ℝ}
    (h : ∀ U, 2 * s.integralOn U - s.integral ≤ b) : ‖s‖ ≤ b := by
  by_contra! hlt
  obtain ⟨t, ht, hd⟩ := (dense_tables μ base).exists_dist_lt s
    (show 0 < (‖s‖ - b) / 4 by linarith)
  obtain ⟨F, hf, he⟩ := ht
  obtain ⟨U, hu⟩ := exact_test hf.layerIntegrable
  change 2 * (ofSimple hf).integralOn U - (ofSimple hf).integral = ‖ofSimple hf‖ at hu
  rw [he] at hu
  have gap (V : X) : |s.integralOn V - t.integralOn V| ≤ ‖s - t‖ := by
    simpa only [sub_eq_add_neg, integralOn_add, integralOn_neg] using
      (s - t).abs_integralOn_le_norm V
  have g := gap ⊤
  change |s.integral - t.integral| ≤ _ at g
  rw [dist_eq_norm] at hd
  linarith [(abs_le.mp g).2, (abs_le.mp (gap U)).1, norm_sub_norm_le s t, h U]

/-- The norm is determined by the signed integrals on opens alone. -/
theorem norm_eq_iSup (base : ClopenGenerated X) (s : SignedLayer μ) :
    ‖s‖ = ⨆ U : X, 2 * s.integralOn U - s.integral := by
  have bdd : BddAbove (Set.range fun U => 2 * s.integralOn U - s.integral) :=
    ⟨‖s‖, by rintro _ ⟨U, rfl⟩; exact s.test_le_norm U⟩
  exact le_antisymm (norm_le_of_tests base s fun U => le_ciSup bdd U)
    (ciSup_le fun U => s.test_le_norm U)

theorem norm_of_monotone (base : ClopenGenerated X) (s : SignedLayer μ)
    (h : Monotone s.integralOn) : ‖s‖ = s.integral := by
  refine le_antisymm (norm_le_of_tests base s fun U => ?_)
    ((le_abs_self _).trans (s.abs_integralOn_le_norm ⊤))
  unfold integral
  linarith [h (show U ≤ ⊤ from le_top)]

end
end LocaleLean.Integration.SignedLayer
