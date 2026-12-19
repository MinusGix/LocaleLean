/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.SubEvent
import LocaleLean.Integration.LevyUpward

/-! # Finding arbitrarily late reports with high conditional prices

A positive sublocale can be covered by an old report at almost its own
cost. On a generating filtration this forces some arbitrarily late cells
to assign it conditional probability arbitrarily close to one.
-/

open scoped LocaleIntegral ENNReal Topology
namespace LocaleLean.Integration.ObservationFiltration
open SigmaCompleteLattice SigmaValuation SigmaSublocale Filter SignedLayer
noncomputable section
variable {X : Type*} [SigmaFrame X] {μ : SigmaValuation X} [IsFiniteValuation μ]
  {F : ObservationFiltration μ} {x : L¹ₗ μ} {t : ℝ}

theorem bound_of_quotes (gen : F.Generates) {N : ℕ}
    (b : ∀ n ≥ N, ∀ i, (F.atTime n).quote x i ≤ t) (U : X) :
    x.integralOn U ≤ t * (μ U).toReal := by
  obtain ⟨V, m, rfl, hv⟩ := (gen U).approx
  have lim : Tendsto (fun n => (μ (V n)).toReal) atTop (𝓝 (μ (σSup V)).toReal) := by
    apply (ENNReal.tendsto_toReal (μ.measure_ne_top _)).comp
    rw [μ.σcontinuous m]
    exact tendsto_atTop_iSup (μ.mono.comp m)
  apply le_of_tendsto_of_tendsto' (x.tendsto_integralOn m) (lim.const_mul t)
  intro j
  obtain ⟨n, hn⟩ := hv j
  let P := F.atTime (max n N)
  have d : P.Decides (V j) := hn.mono (F.refine (le_max_left n N))
  have sum : ∑ i, (μ (P.cell i ⊓ V j)).toReal = (μ (V j)).toReal := by
    rw [← ENNReal.toReal_sum (fun _ _ => μ.measure_ne_top _)]
    apply congrArg ENNReal.toReal
    simpa only [restrict_apply, inf_comm (V j), inf_top_eq, top_inf_eq] using
      P.sum_mass (μ.restrict (V j))
  rw [← P.integralOn_condExp x d, Observation.condExp_apply, Observation.integralOn_table,
    ← sum, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_right (b _ (le_max_right n N) i) ENNReal.toReal_nonneg

/-- A ticket paying its whole positive value on arbitrarily tight
open covers must have high quotes at arbitrarily late times. -/
theorem high_quote (gen : F.Generates) {v : ℝ} (hv : 0 < v)
    (tight : ∀ ε : ℝ, 0 < ε → ∃ U, (μ U).toReal < v + ε ∧ x.integralOn U = v)
    (N : ℕ) (ht : t < 1) : ∃ n ≥ N, ∃ i, t < (F.atTime n).quote x i := by
  by_contra! bad
  obtain ⟨U, hu, hx⟩ := tight _ (mul_pos (sub_pos.mpr ht) hv)
  have b := bound_of_quotes gen bad U
  rw [hx] at b
  have h := mul_le_mul_of_nonneg_left (show v ≤ (μ U).toReal from
    b.trans (mul_le_of_le_one_left ENNReal.toReal_nonneg ht.le)) (sub_nonneg.mpr ht.le)
  linarith only [hu, b, h]

theorem subEvent_high (gen : F.Generates) (fit : IsFitted X)
    {T : SigmaSublocale X} (h : μ.outerSub T ≠ 0) (N : ℕ) (ht : t < 1) :
    ∃ n ≥ N, ∃ i, t < (F.atTime n).quote (subEvent μ fit T) i := by
  apply high_quote gen (ENNReal.toReal_pos h (subMass.finite μ T)) _ N ht
  intro ε he
  obtain ⟨U, le, cheap⟩ := subMass.approx μ T he
  exact ⟨U, cheap, by rw [integralOn_subEvent, inf_eq_left.mpr le]; rfl⟩

end
end LocaleLean.Integration.ObservationFiltration
