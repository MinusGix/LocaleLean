/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.LevyUpward

/-! # When do finite cell ratios give a signed L¹ density?

On a generating filtration the exact condition is uniform integrability
of the ratio tables. Domination on just the observed cells suffices.
-/

namespace LocaleLean.Integration
open SigmaValuation SignedLayer Filter SigmaCompleteLattice
open scoped LocaleIntegral ENNReal Topology
noncomputable section
variable {X : Type*} [SigmaFrame X] {μ : SigmaValuation X} [IsFiniteValuation μ]
  (ν : SigmaValuation X) [IsFiniteValuation ν]

namespace Observation
variable (P : Observation μ)

def ratios : L¹ₗ μ := P.table fun i => (ν (P.cell i)).toReal / P.weight i

theorem ratios_on {U : X} (h : P.Decides U) :
    (P.ratios ν).integralOn U = (ν U).toReal := by
  have s : ∑ i, (ν (P.cell i ⊓ U)).toReal = (ν U).toReal := by
    rw [← ENNReal.toReal_sum (fun _ _ => ν.measure_ne_top _)]
    apply congrArg ENNReal.toReal
    simpa only [restrict_apply, inf_comm U, inf_top_eq, top_inf_eq] using
      P.sum_mass (ν.restrict U)
  rw [← s, ratios, integralOn_table]
  apply Finset.sum_congr rfl
  intro i _
  rcases h i with e|e
  · rw [inf_eq_left.mpr e]
    exact div_mul_cancel₀ _ (P.weight_pos i).ne'
  rw [e.eq_bot]
  simp

end Observation

namespace ObservationFiltration
variable (F : ObservationFiltration μ)

def ratioProcess (n : ℕ) := (F.atTime n).ratios ν

theorem martingale_ratios : F.Martingale (F.ratioProcess ν) := by
  intro m n h
  apply (F.atTime m).unique
  · exact (F.atTime m).condExp_table _
  intro i
  exact ((F.atTime m).ratios_on ν ((F.atTime m).self_refines.decides i)).trans
    ((F.atTime n).ratios_on ν ((F.refine h).decides i)).symm

/-- The derivative is a signed class, determined by its integral on opens. -/
theorem density_iff (gen : F.Generates) :
    (∃ x : L¹ₗ μ, ∀ U, x.integralOn U = (ν U).toReal) ↔
      F.UniformlyIntegrable (F.ratioProcess ν) := by
  rw [(F.martingale_ratios ν).uniform_iff]
  constructor
  · rintro ⟨x, hx⟩
    refine ⟨x, ?_⟩
    funext n
    unfold prices ratioProcess Observation.ratios
    rw [Observation.condExp_apply]
    congr 1
    funext i
    rw [Observation.quote, hx]
  rintro ⟨x, hx⟩
  refine ⟨x, fun U => ?_⟩
  obtain ⟨V, hm, rfl, hv⟩ := (gen U).approx
  have ht : Tendsto (fun i => (ν (V i)).toReal) atTop (𝓝 (ν (σSup V)).toReal) := by
    apply (ENNReal.tendsto_toReal (ν.measure_ne_top _)).comp
    rw [ν.σcontinuous hm]
    exact tendsto_atTop_iSup (ν.mono.comp hm)
  apply tendsto_nhds_unique (x.tendsto_integralOn hm)
  refine ht.congr' (Eventually.of_forall fun i => ?_)
  obtain ⟨n, hn⟩ := hv i
  dsimp only
  rw [← (F.atTime n).integralOn_condExp x hn,
    show (F.atTime n).condExp x = (F.atTime n).ratios ν from congrFun hx n]
  exact ((F.atTime n).ratios_on ν hn).symm

theorem density_of_dominated (gen : F.Generates) {K : ℝ} (hk : 0 ≤ K)
    (bound : ∀ n i, (ν ((F.atTime n).cell i)).toReal ≤ K * (F.atTime n).weight i) :
    ∃! x : L¹ₗ μ, ∀ U, x.integralOn U = (ν U).toReal := by
  have hu : F.UniformlyIntegrable (F.ratioProcess ν) := by
    intro ε hε
    refine ⟨K, hk, fun n => ?_⟩
    unfold ratioProcess Observation.ratios Observation.capped
    rw [Observation.quote_table]
    have eq (i : (F.atTime n).Index) :
        Observation.clip K ((ν ((F.atTime n).cell i)).toReal / (F.atTime n).weight i) =
          (ν ((F.atTime n).cell i)).toReal / (F.atTime n).weight i := by
      apply Observation.clip_eq
      rw [abs_of_nonneg (div_nonneg ENNReal.toReal_nonneg ((F.atTime n).weight_pos i).le)]
      exact (div_le_iff₀ ((F.atTime n).weight_pos i)).mpr (bound n i)
    simpa only [eq, dist_self] using hε
  obtain ⟨x, hx⟩ := (F.density_iff ν gen).mpr hu
  exact ⟨x, hx, fun y hy => SignedLayer.ext fun U => (hy U).trans (hx U).symm⟩

end ObservationFiltration
end
end LocaleLean.Integration
