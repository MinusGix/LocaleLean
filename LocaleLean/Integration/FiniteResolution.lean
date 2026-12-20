/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.RadonNikodym

/-! # Finite observation tests approximate other laws uniformly

Under absolute continuity, equality of the reference prices inside
each cell of a sufficiently fine observation forces arbitrarily close
prices under the second law. The stage is independent of the two opens.
-/

open SigmaValuation Filter
open scoped ENNReal LocaleIntegral Topology
namespace LocaleLean.Integration.ObservationFiltration
variable {X : Type*} [SigmaFrame X] {μ ν : SigmaValuation X}
  [IsFiniteValuation μ] [IsFiniteValuation ν] {F : ObservationFiltration μ}

theorem uniform_cells (gen : F.Generates) (fit : SigmaSublocale.IsFitted X)
    (ac : Random.ran ν ≤ Random.ran μ) {ε : ℝ} (pos : 0 < ε) :
    ∀ᶠ n in atTop, ∀ U V : X,
      (∀ i, μ ((F.atTime n).cell i ⊓ U) = μ ((F.atTime n).cell i ⊓ V)) →
        |(ν U).toReal - (ν V).toReal| < ε := by
  obtain ⟨x,h,_⟩ := density_of_ran_le μ ν fit ac
  have g := (Metric.tendsto_nhds.mp (F.tendsto_prices gen x)) (ε / 2) (half_pos pos)
  filter_upwards [g] with n k
  rw [dist_comm,dist_eq_norm] at k
  let t := F.prices x n
  have d (U : X) : |(ν U).toReal - t.integralOn U| < ε / 2 := by
    rw [← h]
    exact lt_of_le_of_lt (by
      simpa only [sub_eq_add_neg,SignedLayer.integralOn_add,SignedLayer.integralOn_neg] using
        (x - t).abs_integralOn_le_norm U) k
  intro U V e
  have eq : t.integralOn U = t.integralOn V := by
    unfold t prices
    rw [Observation.condExp_apply,Observation.integralOn_table,Observation.integralOn_table]
    simp_rw [e]
  rw [abs_lt]
  have p := abs_lt.mp (d U)
  have q := abs_lt.mp (d V)
  constructor <;> linarith

/-- Two prices which can be realized by opens indistinguishable at
each finite resolution must coincide. The opens can depend on n. -/
theorem eq_of_each_stage (gen : F.Generates) (fit : SigmaSublocale.IsFitted X)
    (ac : Random.ran ν ≤ Random.ran μ) (U V : X)
    (a : ∀ n, ∃ u v, ν U = ν u ∧ ν V = ν v ∧
      ∀ i, μ ((F.atTime n).cell i ⊓ u) = μ ((F.atTime n).cell i ⊓ v)) :
    ν U = ν V := by
  apply (ENNReal.toReal_eq_toReal_iff' (ν.measure_ne_top _) (ν.measure_ne_top _)).mp
  by_contra h
  obtain ⟨n,p⟩ := (uniform_cells gen fit ac (abs_pos.mpr (sub_ne_zero.mpr h))).exists
  obtain ⟨u,v,i,j,k⟩ := a n
  have l := p u v k
  rw [← i,← j] at l
  exact lt_irrefl _ l

end LocaleLean.Integration.ObservationFiltration
