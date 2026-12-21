/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.FittedTests
import LocaleLean.Integration.SignedTransport

/-! # Conditioning signed classes along measured observation maps

A map acts on tests by inverse image. Pullback of prizes is isometric,
and expectation in the other direction is a contractive left inverse.
Only the report base must be fitted. No faithfulness, filtration,
point presentation or continuous intermediate versions are needed.
-/

open scoped LocaleIntegral ENNReal
namespace LocaleLean.Integration.Conditioning
open SigmaValuation SignedLayer
open SigmaSublocale (IsFitted)
noncomputable section
universe u
variable {X Y Z : Type u} [SigmaFrame X] [SigmaFrame Y] [SigmaFrame Z]
  {μ : SigmaValuation X} [IsFiniteValuation μ] {ν : SigmaValuation Y}
  {ρ : SigmaValuation Z} (fit : IsFitted X) (b : X →σ Y) (hm : ∀ U, ν (b U) = μ U)

include hm in
theorem finite_of_marginal : IsFiniteValuation ν := by
  refine ⟨?_⟩
  rw [← b.map_top, hm]
  exact μ.measure_ne_top _

include fit hm in
private theorem weighted_report (f : 𝓛₊ Y) (hf : (f •ₗ ν) ⊤ ≠ ⊤) :
    ∃ s : L¹ₗ μ, ∀ U, s.integralOn U = ((f •ₗ ν) (b U)).toReal := by
  let := finite_of_marginal b hm
  let : IsFiniteValuation ((f •ₗ ν).map b) := ⟨by rwa [map_apply, b.map_top]⟩
  apply (density_of_ran_le μ ((f •ₗ ν).map b) fit _).exists
  apply (Random.ran_le_iff_full μ fit _).mpr
  intro U hu
  rw [map_apply, map_apply, b.map_top]
  exact weighted_full (by rw [hm, hu, ← hm ⊤, b.map_top]) _

include fit hm in
theorem calibrated_class (x : L¹ₗ ν) :
    ∃! s : L¹ₗ μ, ∀ U, s.integralOn U = x.integralOn (b U) := by
  induction x using Quotient.inductionOn with
  | _ p =>
    obtain ⟨s, hs⟩ := weighted_report fit b hm p.pos (p.pos_fin_on _)
    obtain ⟨t, ht⟩ := weighted_report fit b hm p.neg (p.neg_fin_on _)
    have cal (U) : (s - t).integralOn U = p.integralOn (b U) := by
      rw [← integralOnL_apply, map_sub, integralOnL_apply, integralOnL_apply, hs, ht]
      rfl
    exact ⟨s - t, cal, fun y hy => SignedLayer.ext fun U => (hy U).trans (cal U).symm⟩

private def average (x : L¹ₗ ν) : L¹ₗ μ := (calibrated_class fit b hm x).exists.choose

private theorem average_on (x : L¹ₗ ν) (U : X) :
    (average fit b hm x).integralOn U = x.integralOn (b U) :=
  (calibrated_class fit b hm x).exists.choose_spec U

private theorem norm_average (x : L¹ₗ ν) : ‖average fit b hm x‖ ≤ ‖x‖ := by
  apply norm_le_of_fitted_tests fit
  intro U
  rw [integral, average_on, average_on, b.map_top]
  exact x.test_le_norm _

/-- Conditional expectation on the reporting space, specified by integration
over reports. -/
def expect : L¹ₗ ν →L[ℝ] L¹ₗ μ :=
  LinearMap.mkContinuous
    { toFun := average fit b hm
      map_add' := by
        intro x y
        apply SignedLayer.ext
        intro U
        rw [average_on, integralOn_add, integralOn_add, average_on, average_on]
      map_smul' := by
        intro r x
        apply SignedLayer.ext
        intro U
        rw [average_on, integralOn_smul, integralOn_smul, average_on, RingHom.id_apply] }
    1 fun x => by rw [one_mul]; exact norm_average fit b hm x

theorem expect_on (x : L¹ₗ ν) (U : X) :
    (expect fit b hm x).integralOn U = x.integralOn (b U) := average_on fit b hm x U

theorem norm_expect_le (x : L¹ₗ ν) : ‖expect fit b hm x‖ ≤ ‖x‖ := norm_average fit b hm x

theorem expect_integral (x : L¹ₗ ν) : (expect fit b hm x).integral = x.integral := by
  rw [integral, expect_on, b.map_top, integral]

theorem expect_mono {x y : L¹ₗ ν} (h : Monotone (y - x).integralOn) :
    Monotone (expect fit b hm y - expect fit b hm x).integralOn := by
  rw [← map_sub]
  exact fun _ _ le => by rw [expect_on, expect_on]; exact h (b.monotone le)

theorem expect_id (x : L¹ₗ μ) :
    expect fit SigmaFrameHom.id (ν := μ) (fun _ => rfl) x = x :=
  SignedLayer.ext fun _ => expect_on _ _ _ _ _

theorem expect_observed [IsFiniteValuation ν] (U : X) :
    expect fit b hm (event ν (b U)) = event μ U := by
  apply SignedLayer.ext
  intro V
  rw [expect_on, integralOn_event, ← map_inf, hm, integralOn_event]

include fit in
/-- Use equality in measure at each rational cut. It remains true on
intersection with an arbitrary new report, even if ν is unfaithful. -/
theorem pullback_eq {p q : IntegrablePair μ} (hp : mk p = mk q) :
    mk (p.pullback b hm) = mk (q.pullback b hm) := by
  let := finite_of_marginal b hm
  apply (mk_eq_iff _ _).mpr
  apply (IntegrablePair.integralOn_eq_iff _ _).mpr
  change (p.pos.pullback b + q.neg.pullback b) •ₗ ν =
    (q.pos.pullback b + p.neg.pullback b) •ₗ ν
  rw [← LowerFunction.pullback_add, ← LowerFunction.pullback_add]
  ext V
  rw [layerValuation_apply, layerValuation_apply, layerIntegral, layerIntegral]
  apply congrArg
  funext t
  have eq := congrArg (fun k : 𝓛₊ _ => k.above t) ((mk_eq_iff_random fit p q).mp hp)
  have eq' := (Random.ran_rel_iff μ fit _ _).mp (SigmaSublocale.Quotient.mk_eq_mk.mp eq)
  rw [restrict_apply, restrict_apply]
  apply Reduction.eq_mass
  apply (Reduction.rel ν).inf_congr ((Reduction.rel ν).refl V)
  apply (Random.fullMeasure_rel_iff ν _ _).mpr
  rw [LowerFunction.pullback_above, LowerFunction.pullback_above, ← map_inf, hm, hm, hm]
  exact eq'

/-- Inverse image of classes, including into an unfaithful experiment. -/
def pullClass : L¹ₗ μ →L[ℝ] L¹ₗ ν :=
  transportOfCompatible b hm (pullback_eq fit b hm)

theorem pullClass_mk (p : IntegrablePair μ) :
    pullClass fit b hm (mk p) = mk (p.pullback b hm) := rfl

theorem pullClass_eq_transport (hν : Random.IsFaithful ν) :
    pullClass fit b hm = transport fit hν b hm := rfl

theorem expect_pull (x : L¹ₗ μ) : expect fit b hm (pullClass fit b hm x) = x := by
  induction x using Quotient.inductionOn with
  | _ p =>
    apply SignedLayer.ext
    intro U
    rw [expect_on]
    exact p.integralOn_pullback b hm U

theorem norm_pullClass (x : L¹ₗ μ) : ‖pullClass fit b hm x‖ = ‖x‖ := by
  refine le_antisymm (norm_transportOfCompatible_le b hm (pullback_eq fit b hm) x) ?_
  exact (congrArg norm (expect_pull fit b hm x)).ge.trans (norm_expect_le fit b hm _)

theorem pullClass_injective : Function.Injective (pullClass fit b hm) :=
  Function.LeftInverse.injective (expect_pull fit b hm)

variable [IsFiniteValuation ν] (fy : IsFitted Y) (c : Y →σ Z) (hc : ∀ V, ρ (c V) = ν V)

/-- Tower law for arbitrary signed prizes. -/
theorem expect_comp (x : L¹ₗ ρ) :
    expect fit b hm (expect fy c hc x) =
      expect fit (c.comp b) (fun U => (hc _).trans (hm U)) x := by
  apply SignedLayer.ext
  intro U
  rw [expect_on, expect_on]
  exact (expect_on fit (c.comp b) (fun T => (hc _).trans (hm T)) x U).symm

theorem pullClass_comp (x : L¹ₗ μ) :
    pullClass fy c hc (pullClass fit b hm x) =
      pullClass fit (c.comp b) (fun U => (hc _).trans (hm U)) x := by
  induction x using Quotient.inductionOn with
  | _ p => exact congrArg mk (pair_triangle (h := b) (hm := hm) c hc (c.comp b)
      (fun U => (hc _).trans (hm U)) (fun _ => rfl) p)

end
end LocaleLean.Integration.Conditioning
