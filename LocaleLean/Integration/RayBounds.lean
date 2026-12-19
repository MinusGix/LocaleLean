/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/

import LocaleLean.Integration.Representative

/-! # Strict cuts and signed averages

A continuous representative on a report has average above each
lower bound certified there and below each certified upper bound.
Conversely, on a faithful base, estimates on every subreport force
the corresponding bound on the real itself.
-/

open scoped LocaleIntegral ENNReal
namespace LocaleLean.Integration.SignedLayer.Represents
open SigmaValuation Reals
noncomputable section
variable {X : Type*} [SigmaFrame X] {μ : SigmaValuation X}
  {x : SignedLayer μ} {F : C X} {U : X}

private theorem lower {q : ℚ} (le : U ≤ F (upperRay q)) :
    ENNReal.ofReal (q : ℝ) * μ U ≤ ((NonnegFunction.posPart F).toLower •ₗ μ) U := by
  have h : U ≤ (NonnegFunction.posPart F).toLower.above q := by
    rw [NonnegFunction.toLower_above, NonnegFunction.toC_posPart, C.posPart, C.max_upperRay]
    exact le.trans le_sup_left
  have a := layerIntegral_markov (μ.restrict U) (NonnegFunction.posPart F).toLower q
  rw [restrict_apply, inf_eq_left.mpr h] at a
  exact a

private theorem upper {q : ℚ} (le : U ≤ F (lowerRay q)) :
    ((NonnegFunction.posPart F).toLower •ₗ μ) U ≤ ENNReal.ofReal (q : ℝ) * μ U := by
  rw [layerValuation_apply, ← layerIntegral_step μ q U]
  apply Horizontal.area_mono
  intro r
  dsimp only
  rw [restrict_apply, LocaleLean.LowerFunction.step_above]
  split
  · exact μ.le_map_top _
  rename_i hr
  split
  · exact μ.mono inf_le_left
  rename_i ht
  rw [NonnegFunction.toLower_above, NonnegFunction.toC_posPart, C.posPart, C.max_upperRay,
    C.ofReal_upperRay, propEmbed_apply, ite_eq_right (show ¬ (r : ℝ) < 0 by exact_mod_cast hr),
    sup_bot_eq]
  have e : U ⊓ F (upperRay r) = ⊥ := by
    apply bot_unique
    rw [inf_comm]
    refine (inf_le_inf_left _ le).trans ?_
    rw [← F.map_inf, upperRay_inf_lowerRay_of_le (le_of_not_gt ht), F.map_bot]
  rw [e]

private theorem diff (r m : ℝ) :
    (ENNReal.ofReal r).toReal * m - (ENNReal.ofReal (-r)).toReal * m = r * m := by
  rcases le_total 0 r with h | h
  · rw [ENNReal.toReal_ofReal h, ENNReal.ofReal_of_nonpos (neg_nonpos.mpr h)]
    simp
  · rw [ENNReal.toReal_ofReal (neg_nonneg.mpr h), ENNReal.ofReal_of_nonpos h]
    simp

variable [IsFiniteValuation μ]

theorem on_upperRay (rep : x.Represents F) {q : ℚ} (le : U ≤ F (upperRay q)) :
    (q : ℝ) * (μ U).toReal ≤ x.integralOn U := by
  obtain ⟨h, rfl⟩ := rep
  have a := ENNReal.toReal_mono (h.parts.pos_fin_on U) (lower le)
  have l : U ≤ (C.neg F) (lowerRay (-q)) := by
    rw [C.neg_apply, neg_lowerRay, _root_.neg_neg]
    exact le
  have b := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (μ.measure_ne_top U)) (upper (μ := μ) l)
  rw [ENNReal.toReal_mul] at a
  rw [Rat.cast_neg, ENNReal.toReal_mul] at b
  rw [integralOn_mk, IntegrablePair.integralOn, ← diff (q : ℝ)]
  exact sub_le_sub a b

theorem on_lowerRay (rep : x.Represents F) {q : ℚ} (le : U ≤ F (lowerRay q)) :
    x.integralOn U ≤ (q : ℝ) * (μ U).toReal := by
  obtain ⟨h, rfl⟩ := rep
  have a := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (μ.measure_ne_top U)) (upper (μ := μ) le)
  have l : U ≤ (C.neg F) (upperRay (-q)) := by
    rw [C.neg_apply, neg_upperRay, _root_.neg_neg]
    exact le
  have b := ENNReal.toReal_mono (h.parts.neg_fin_on U) (lower l)
  rw [ENNReal.toReal_mul] at a
  rw [Rat.cast_neg, ENNReal.toReal_mul] at b
  rw [integralOn_mk, IntegrablePair.integralOn, ← diff (q : ℝ)]
  exact sub_le_sub a b

/-- Bounds on all the averages give an open interval certificate.
Both endpoint inequalities have slack. -/
theorem interval_of_averages (rep : x.Represents F) (faith : Random.IsFaithful μ)
    {a b : ℝ} {p q : ℚ} (lo : (p : ℝ) < a) (hi : b < (q : ℝ))
    (avg : ∀ V ≤ U, a * (μ V).toReal ≤ x.integralOn V ∧
      x.integralOn V ≤ b * (μ V).toReal) : U ≤ F (gen p q) := by
  have pos (V : X) (h : V ≠ ⊥) : 0 < (μ V).toReal :=
    ENNReal.toReal_pos (fun e => h ((faith _ _ bot_le (μ.map_bot.trans e.symm)).symm))
      (μ.measure_ne_top _)
  rw [gen_eq_upperRay_inf_lowerRay, F.map_inf]
  apply le_inf
  · obtain ⟨r, l, h⟩ := exists_rat_btwn lo
    have ne : U ⊓ F (lowerRay r) = ⊥ := by
      by_contra bad
      exact (mul_lt_mul_of_pos_right h (pos _ bad)).not_ge
        ((avg _ inf_le_left).1.trans (rep.on_lowerRay inf_le_right))
    calc
      U = U ⊓ (F (upperRay p) ⊔ F (lowerRay r)) := by
        rw [← F.map_sup, upperRay_sup_lowerRay_of_lt (show p < r by exact_mod_cast l),
          F.map_top, inf_top_eq]
      _ ≤ _ := by rw [inf_sup_left, ne, sup_bot_eq]; exact inf_le_right
  · obtain ⟨r, h, l⟩ := exists_rat_btwn hi
    have ne : U ⊓ F (upperRay r) = ⊥ := by
      by_contra bad
      exact (mul_lt_mul_of_pos_right h (pos _ bad)).not_ge
        ((rep.on_upperRay inf_le_right).trans (avg _ inf_le_left).2)
    calc
      U = U ⊓ (F (upperRay r) ⊔ F (lowerRay q)) := by
        rw [← F.map_sup, upperRay_sup_lowerRay_of_lt (show r < q by exact_mod_cast l),
          F.map_top, inf_top_eq]
      _ ≤ _ := by rw [inf_sup_left, ne, bot_sup_eq]; exact inf_le_right

end
end LocaleLean.Integration.SignedLayer.Represents
