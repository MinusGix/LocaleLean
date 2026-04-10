/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LocaleLean.Measure.SigmaValuation
import Mathlib.Topology.Sets.Opens
import Mathlib.MeasureTheory.Measure.MeasureSpace
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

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

end SigmaValuation
