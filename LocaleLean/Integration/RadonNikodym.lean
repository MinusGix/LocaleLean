/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.DensityApproximation
import LocaleLean.Integration.ValuationDerivative

/-! # A signed Radon–Nikodým theorem on fitted σ-frames

For finite laws, preservation of null sublocales is necessary and
sufficient for a signed L¹ derivative. There is no generating sequence,
domination constant or spatial presentation in the hypotheses.
-/

open scoped LocaleIntegral ENNReal Topology
namespace LocaleLean.Integration
open SigmaValuation SigmaSublocale Filter SignedLayer
noncomputable section
variable {X : Type*} [SigmaFrame X] (μ ν : SigmaValuation X)
  [IsFiniteValuation μ] [IsFiniteValuation ν] (fit : IsFitted X)

include fit in
/-- The open tests of a signed class factor through Ran. -/
theorem ran_le_of_density {x : L¹ₗ μ} (hx : ∀ U, x.integralOn U = (ν U).toReal) :
    Random.ran ν ≤ Random.ran μ := by
  apply (Random.ran_le_iff_full μ fit ν).mpr
  intro U h
  have e : SigmaSublocale.Quotient.mkHom (Random.ran μ) U =
      SigmaSublocale.Quotient.mkHom (Random.ran μ) ⊤ :=
    SigmaSublocale.Quotient.mk_eq_mk.mpr
      ((Random.ran_rel_iff μ fit _ _).mpr (by rw [inf_top_eq, h]; exact ⟨rfl, rfl⟩))
  apply (ENNReal.toReal_eq_toReal_iff' (ν.measure_ne_top _) (ν.measure_ne_top _)).mp
  rw [← hx, ← hx, ← integralOn_toRandom fit x U, e, integralOn_toRandom]

include fit in
/-- Approximate in norm and simultaneously on all complemented sublocales. -/
theorem density_with_approximation (le : Random.ran ν ≤ Random.ran μ) :
    ∃ x : L¹ₗ μ, (∀ U, x.integralOn U = (ν U).toReal) ∧
      ∀ ε : ℝ, 0 < ε → ∃ y : L¹ₗ μ, ‖x - y‖ < ε ∧ ∃ f, OpenSum μ f ∧
        (∀ U, y.integralOn U = f (openSub U)) ∧
        ∀ T, IsComplemented T → |f T - subMass ν T| < ε := by
  let r := fun n : ℕ => 1 / (n + 1 : ℝ)
  have zero : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose f sums err using fun n => DensityApproximation.approximate μ ν fit le
    (show 0 < r n by unfold r; positivity)
  choose x hx using fun n => (sums n).realizes fit
  have cc : CauchySeq x := by
    apply Metric.cauchySeq_iff.mpr
    intro ε he
    obtain ⟨N, hn⟩ := eventually_atTop.1 (zero.eventually
      (gt_mem_nhds (show 0 < ε / 6 by positivity)))
    refine ⟨N, fun n en m em => ?_⟩
    have test (U) : (x n - x m).integralOn U = f n (openSub U) - f m (openSub U) := by
      rw [← integralOnL_apply, map_sub, integralOnL_apply, integralOnL_apply, hx, hx]
    obtain ⟨Z, hz, b⟩ := ((sums n).sub (sums m)).norm_test fit test
    have t : IsComplemented (⊤ : SigmaSublocale X) := ⟨_, isCompl_top_bot⟩
    rw [dist_eq_norm]
    apply b.trans_lt
    linarith only [(abs_lt.mp (err n Z hz)).2, (abs_lt.mp (err m Z hz)).1,
      (abs_lt.mp (err n ⊤ t)).1, (abs_lt.mp (err m ⊤ t)).2, hn n en, hn m em]
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete cc
  have rep (U) : y.integralOn U = (ν U).toReal := by
    apply tendsto_nhds_unique ((integralOnL μ U).continuous.continuousAt.tendsto.comp hy)
    apply Metric.tendsto_nhds.mpr
    intro ε he
    filter_upwards [zero.eventually (gt_mem_nhds he)] with n hn
    change dist ((x n).integralOn U) (ν U).toReal < ε
    rw [hx, Real.dist_eq, ← subMass.opened]
    exact (err n _ ⟨_, openSub_isCompl_closedSub U⟩).trans hn
  refine ⟨y, rep, fun ε he => ?_⟩
  obtain ⟨n, hn, en⟩ := ((Metric.tendsto_nhds.mp hy ε he).and
    (zero.eventually (gt_mem_nhds he))).exists
  rw [dist_comm, dist_eq_norm] at hn
  exact ⟨x n, hn, f n, sums n, hx n, fun T ht => (err n T ht).trans en⟩

include fit in
/-- Take the L¹ limit of increasingly accurate finite open bets. -/
theorem density_of_ran_le (le : Random.ran ν ≤ Random.ran μ) :
    ∃! x : L¹ₗ μ, ∀ U, x.integralOn U = (ν U).toReal := by
  obtain ⟨y, rep, _⟩ := density_with_approximation μ ν fit le
  exact ⟨y, rep, fun z hz => SignedLayer.ext fun U => (hz U).trans (rep U).symm⟩

include fit in
theorem density_iff_ran_le :
    (∃! x : L¹ₗ μ, ∀ U, x.integralOn U = (ν U).toReal) ↔ Random.ran ν ≤ Random.ran μ :=
  ⟨fun h => ran_le_of_density μ ν fit h.choose_spec.1, density_of_ran_le μ ν fit⟩

include fit in
/-- Absolute continuity tests every sublocale, including closed
complements of full opens. Testing only null opens would be too weak. -/
theorem density_iff_null :
    (∃! x : L¹ₗ μ, ∀ U, x.integralOn U = (ν U).toReal) ↔
      ∀ Z, μ.outerSub Z = 0 → ν.outerSub Z = 0 :=
  (density_iff_ran_le μ ν fit).trans (Random.ran_le_iff_null μ fit ν)

include fit in
/-- In particular every finite law on a faithful fitted base has a
unique signed L¹ density relative to its reference law. -/
theorem density_of_faithful (faith : Random.IsFaithful μ) :
    ∃! x : L¹ₗ μ, ∀ U, x.integralOn U = (ν U).toReal := by
  apply density_of_ran_le μ ν fit
  rw [(Random.ran_eq_top_iff μ fit).mpr faith]
  exact le_top

include fit in
/-- With a generating observation sequence the cell ratios detect the
same relation between the laws, regardless of which sequence was used. -/
theorem ObservationFiltration.uniform_ratios_iff (F : ObservationFiltration μ)
    (gen : F.Generates) :
    F.UniformlyIntegrable (F.ratioProcess ν) ↔ Random.ran ν ≤ Random.ran μ := by
  rw [← F.density_iff ν gen]
  exact ⟨fun ⟨_, h⟩ => ran_le_of_density μ ν fit h,
    fun h => (density_of_ran_le μ ν fit h).exists⟩

end
end LocaleLean.Integration
