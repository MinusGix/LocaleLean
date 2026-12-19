/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LocaleLean.Measure.SigmaValuation
import Mathlib.Topology.Sets.Opens
import Mathlib.MeasureTheory.Measure.MeasureSpace
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.UniformOn
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Measure-to-SigmaValuation bridge and Cantor space

This file provides the bridge from Mathlib's `MeasureTheory.Measure` to our
`SigmaValuation` on `TopologicalSpace.Opens`, and begins the construction of
Cantor space `2^ω = ℕ → Bool` as a σ-locale with the uniform probability measure.

## Main definitions

* `SigmaValuation.ofMeasure` — given a Borel measure `μ` on a topological space `α`,
  produces a `SigmaValuation (Opens α)` by restricting `μ` to open sets.

## Main results

* Modularity follows from `measure_union_add_inter`
* σ-continuity follows from `Monotone.measure_iUnion`
-/

universe u

open TopologicalSpace MeasureTheory SigmaCompleteLattice ENNReal

namespace SigmaValuation

variable {α : Type u} [TopologicalSpace α] [MeasurableSpace α]

/-- The σ-continuity condition for measures on opens. -/
private theorem measure_σSup_eq (μ : Measure α)
    (f : ℕ → Opens α) (hf : Monotone f) :
    μ (σSup f : Opens α) = ⨆ i, μ (f i : Set α) := by
  -- σSup f = ⨆ i, f i for Opens (from CompleteLattice.toSigmaCompleteLattice)
  change μ ((⨆ i, f i : Opens α) : Set α) = ⨆ i, μ ((f i : Opens α) : Set α)
  rw [Opens.coe_iSup]
  have hf' : Monotone (fun i => (f i : Set α)) :=
    fun i j h => SetLike.coe_subset_coe.mpr (hf h)
  exact hf'.measure_iUnion

/-- Construct a `SigmaValuation` on `Opens α` from a Borel measure `μ` on `α`.

This bridges Mathlib's measure theory to our σ-valuation framework. The modularity
axiom uses `measure_union_add_inter` and σ-continuity uses `Monotone.measure_iUnion`. -/
def ofMeasure [BorelSpace α] (μ : Measure α) :
    SigmaValuation (Opens α) where
  toFun U := μ U
  map_bot' := by simp [Opens.coe_bot, measure_empty]
  monotone' := fun U V h => measure_mono (SetLike.coe_subset_coe.mpr h)
  modular' := fun U V => by
    -- μ(U) + μ(V) = μ(U ⊔ V) + μ(U ⊓ V)
    -- U ⊔ V as Opens has carrier U.carrier ∪ V.carrier
    -- U ⊓ V as Opens has carrier U.carrier ∩ V.carrier
    change μ (U : Set α) + μ (V : Set α) =
      μ ((U ⊔ V : Opens α) : Set α) + μ ((U ⊓ V : Opens α) : Set α)
    rw [Opens.coe_sup, Opens.coe_inf]
    exact (measure_union_add_inter
      (U : Set α) V.2.measurableSet).symm
  σcontinuous' := fun f hf => measure_σSup_eq μ f hf

instance finite_ofMeasure [BorelSpace α] (μ : Measure α) [IsFiniteMeasure μ] :
    IsFiniteValuation (ofMeasure μ) where
  measure_top_lt_top := MeasureTheory.measure_ne_top μ _

end SigmaValuation

/-! ## Uniform probability measure on Cantor space `ℕ → Bool` -/

namespace CantorSpace

open ProbabilityTheory MeasureTheory Measure SigmaValuation

/-- The fair coin measure on `Bool`: uniform distribution giving each value probability `1/2`. -/
noncomputable def fairCoin : Measure Bool := uniformOn Set.univ

instance fairCoin_isProbabilityMeasure : IsProbabilityMeasure fairCoin :=
  isProbabilityMeasure_uniformOn Set.finite_univ ⟨true, Set.mem_univ _⟩

/-- The uniform probability measure on Cantor space `ℕ → Bool`:
the infinite product of fair coin flips. -/
noncomputable def cantorMeasure : Measure (ℕ → Bool) :=
  Measure.infinitePi (fun _ => fairCoin)

instance : IsProbabilityMeasure cantorMeasure :=
  show IsProbabilityMeasure (Measure.infinitePi (fun _ => fairCoin)) from inferInstance

/-- The Cantor space σ-valuation: restriction of the uniform measure to opens. -/
noncomputable def cantorValuation : SigmaValuation (Opens (ℕ → Bool)) :=
  SigmaValuation.ofMeasure cantorMeasure

instance : SigmaValuation.IsProbabilityValuation cantorValuation where
  measure_top := by
    change cantorMeasure (⊤ : Opens (ℕ → Bool)) = 1
    rw [Opens.coe_top]
    exact measure_univ

/-! ### Singleton measure zero -/

theorem fairCoin_singleton (b : Bool) : fairCoin {b} = 2⁻¹ := by
  change uniformOn Set.univ {b} = 2⁻¹
  rw [uniformOn_univ, Measure.count_singleton, Fintype.card_bool]
  simp

/-- Every singleton `{x}` in Cantor space has measure zero under the uniform measure. -/
theorem cantorMeasure_singleton (x : ℕ → Bool) : cantorMeasure {x} = 0 := by
  change Measure.infinitePi (fun _ => fairCoin) {x} = 0
  rw [Measure.infinitePi_singleton]
  simp_rw [fairCoin_singleton]
  -- Goal: ∏' i : ℕ, (2⁻¹ : ℝ≥0∞) = 0
  apply le_antisymm _ (zero_le)
  -- ∀ n, (∏' i : ℕ, 2⁻¹) ≤ 2⁻¹ ^ n
  have h_le : ∀ n : ℕ, (∏' _ : ℕ, (2⁻¹ : ℝ≥0∞)) ≤ 2⁻¹ ^ n := by
    intro n
    rw [ENNReal.tprod_eq_iInf_prod (fun _ => ENNReal.inv_le_one.mpr (by norm_num))]
    exact iInf_le_of_le (Finset.range n) (by simp [Finset.prod_const, Finset.card_range])
  -- 2⁻¹ ^ n → 0 since 2⁻¹ < 1
  exact ge_of_tendsto'
    (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (ENNReal.inv_lt_one.mpr (by norm_num)))
    h_le

end CantorSpace
