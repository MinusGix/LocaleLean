/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.Layer
import LocaleLean.LowerReals.Continuous
import LocaleLean.Integration.UniformLower

/-! # Comparing horizontal integration with clopen simple integration -/

namespace LocaleLean.Integration
open Reals SigmaValuation
open scoped ENNReal
universe u
variable {X : Type u} [SigmaFrame X]

/-- On a partition cell a simple function has constant width below its coefficient. -/
theorem layerValuation_cell (μ : SigmaValuation X) (f : NonnegFunction X)
    (S : Clopen X) (c : ℚ) (h : C.pullback S.restrict f.toC = C.ofReal (c : ℝ)) :
    layerValuation μ f.toLower S.elt = ENNReal.ofReal (c : ℝ) * μ S.elt := by
  apply Horizontal.area_rectangle
  intro q _
  have he := congrArg (fun g : C _ => g (upperRay q)) h
  change S.restrict (f.toC (upperRay q)) = (C.ofReal (c : ℝ) : C _) (upperRay q) at he
  rw [C.ofReal_upperRay, propEmbed_apply] at he
  change μ (S.elt ⊓ f.toC (upperRay q)) = _
  rw [inf_comm]
  by_cases hq : q < c
  · rw [ite_eq_left (show (q : ℝ) < c by exact_mod_cast hq), ← S.restrict.map_top] at he
    have hh : f.toC (upperRay q) ⊓ S.elt = ⊤ ⊓ S.elt :=
      SigmaSublocale.Quotient.mk_eq_mk.mp he
    rw [hh, top_inf_eq, ite_eq_left hq]
  · rw [ite_eq_right (show ¬ (q : ℝ) < c by exact_mod_cast hq), ← S.restrict.map_bot] at he
    have hh : f.toC (upperRay q) ⊓ S.elt = ⊥ ⊓ S.elt :=
      SigmaSublocale.Quotient.mk_eq_mk.mp he
    rw [hh, bot_inf_eq, μ.map_bot, ite_eq_right hq]

/-- Agreement on every nonnegative rational simple, even for infinite valuations. -/
@[simp] theorem layerIntegral_ofSimple (μ : SigmaValuation X) {F : C X}
    (hF : IsNonnegSimple F) :
    layerIntegral μ (NonnegFunction.ofSimple hF).toLower = simpleIntegral μ F hF := by
  let s := hF.choose
  have hs : s.IsDisjointCover := hF.choose_spec.1
  have he : s.eval = F := hF.choose_spec.2.2
  rw [simpleIntegral_eq_weightedSum μ hF hs he]
  let f := NonnegFunction.ofSimple hF
  have hsum := SimpleRep.sum_measure_eq_measure_cover (layerValuation μ f.toLower) hs.1
  rw [hs.2, show (⊤ : Clopen X).elt = ⊤ from rfl, layerValuation_top] at hsum
  rw [← hsum]
  unfold SimpleRep.weightedSum
  congr 1
  apply List.map_congr_left
  intro a ha
  apply layerValuation_cell
  change C.pullback a.2.restrict F = _
  rw [← he]
  exact SimpleRep.restrict_eval_of_mem hs.1 ha le_rfl

/-- Every old simple minorant also bounds the horizontal integral. -/
theorem nonnegIntegral_le_layerIntegral (μ : SigmaValuation X) (f : NonnegFunction X) :
    nonnegIntegral μ f ≤ layerIntegral μ f.toLower := by
  apply lowerIntegral_le
  intro s hs h
  rw [← layerIntegral_ofSimple μ hs]
  exact layerIntegral_mono μ (NonnegFunction.toLower_le_iff.mpr h)

/-- Uniform approximations give simple majorants as well as minorants.
Their integral gap can be made arbitrarily small under a probability valuation. -/
theorem layerIntegral_eq_nonnegIntegral (μ : SigmaValuation X) [IsProbabilityValuation μ]
    (f : NonnegFunction X) (hf : UniformSimple f.toC) :
    layerIntegral μ f.toLower = nonnegIntegral μ f := by
  refine le_antisymm ?_ (nonnegIntegral_le_layerIntegral μ f)
  have hfin := lowerIntegral_ne_top_of_uniformSimple μ hf f.nonneg
  by_contra! h
  obtain ⟨q, hq, hlo, hhi⟩ := ENNReal.lt_iff_exists_rat_btwn.mp h
  have hgap := (ENNReal.lt_ofReal_iff_toReal_lt hfin).mp hlo
  obtain ⟨r, hr, hrq⟩ := exists_rat_btwn
    (show (0 : ℝ) < (q - (lowerIntegral μ f.toC).toReal) / 2 by linarith)
  have hr' : 0 < r := by exact_mod_cast hr
  obtain ⟨s, hs, hS⟩ := hf
  obtain ⟨n, hn⟩ := hS r hr'
  have ha := hn n le_rfl
  have hu := (uniform_error_bounds ha).2
  have hs' := (hs n).add (IsSimple.ofRat r)
  have hp := (isNonnegSimple_iff _).mpr ⟨hs', f.nonneg.trans hu⟩
  have hm : layerIntegral μ f.toLower ≤ simpleIntegral μ _ hp := by
    rw [← layerIntegral_ofSimple μ hp]
    exact layerIntegral_mono μ (NonnegFunction.toLower_le_iff.mpr hu)
  have hb := (ENNReal.ofReal_lt_iff_lt_toReal (show (0 : ℝ) ≤ q by exact_mod_cast hq)
    ((hp.integrable_iff μ).mp hs'.integrable)).mp (hhi.trans_le hm)
  rw [← signedSimpleIntegral_eq_nonneg μ hs'.integrable hp,
    signedSimpleIntegral_add μ (hs n).integrable (IsSimple.ofRat r).integrable,
    signedSimpleIntegral_eq_nonneg μ _ (IsNonnegSimple.ofRat hr'.le),
    simpleIntegral_ofRat μ hr'.le, IsProbabilityValuation.measure_top, mul_one,
    ENNReal.toReal_ofReal hr.le] at hb
  have he := (abs_le.mp (lowerIntegral_error_le μ f.nonneg (hs n) hr'.le ha hfin)).2
  linarith

end LocaleLean.Integration
