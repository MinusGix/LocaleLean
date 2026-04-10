/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LocaleLean.CantorSpace
import LocaleLean.Random

/-!
# Example 6.5: Pointlessness of random sequences on Cantor space

The locale of random sequences on Cantor space `2^ω = ℕ → Bool` has no points.
That is, for the uniform probability measure `λ` on `ℕ → Bool`, the sublocale `Ran(λ)`
contains no spatial point `x : ℕ → Bool`.

This is Simpson's Example 6.5: no individual sequence is random in the measure-theoretic sense.

## Main results

* `CantorSpace.ran_has_no_points` — for any `x : ℕ → Bool`, the evaluation point at `x`
  does not live in `Ran(cantorValuation)`.

## References

* [A. Simpson, *Measure, Randomness, and Sublocales*][simpson2011], Example 6.5
-/

universe u

open TopologicalSpace MeasureTheory SigmaCompleteLattice ENNReal
open SigmaCongr Random

namespace CantorSpace

/-! ### Points living in sublocales -/

/-- A spatial point `x` *lives in* a σ-sublocale `Y` of a topological space if the
evaluation `U ↦ (x ∈ U)` respects the congruence `Y`: whenever `Y` identifies two
opens `U` and `V`, then `x ∈ U ↔ x ∈ V`. -/
def PointLivesIn {α : Type u} [TopologicalSpace α] (x : α) (Y : SigmaCongr (Opens α)) : Prop :=
  ∀ U V : Opens α, Y.rel U V → (x ∈ U ↔ x ∈ V)

/-! ### The open complement of a singleton -/

/-- The open complement of a singleton `{x}` in a T1 space, as an element of `Opens α`. -/
def openCompl {α : Type u} [TopologicalSpace α] [T1Space α] (x : α) : Opens α :=
  ⟨{x}ᶜ, isOpen_compl_singleton⟩

theorem not_mem_openCompl {α : Type u} [TopologicalSpace α] [T1Space α] (x : α) :
    x ∉ openCompl x :=
  Set.notMem_compl_iff.mpr (Set.mem_singleton x)

/-! ### Measure of the complement -/

/-- The complement of any singleton has full measure under the Cantor valuation. -/
theorem cantorValuation_openCompl (x : ℕ → Bool) :
    cantorValuation (openCompl x) = 1 := by
  change cantorMeasure ↑(openCompl x) = 1
  change cantorMeasure ({x}ᶜ) = 1
  rw [prob_compl_eq_one_sub (measurableSet_singleton x), cantorMeasure_singleton, tsub_zero]

/-! ### Pointlessness of Ran(λ) -/

/-- `Ran(λ)` identifies `⊤` with the open complement of any singleton. -/
theorem ran_rel_top_openCompl
    (hfit : SigmaCongr.IsFitted (Opens (ℕ → Bool))) (x : ℕ → Bool) :
    (ran cantorValuation).rel ⊤ (openCompl x) := by
  rw [ran_rel_iff cantorValuation hfit]
  constructor <;> simp only [top_inf_eq]
  rw [SigmaValuation.IsProbabilityValuation.measure_top, cantorValuation_openCompl]

/-- **Example 6.5** (Simpson): No spatial point lives in `Ran(λ)` on Cantor space.

For any `x : ℕ → Bool`, the sublocale `Ran(cantorValuation)` identifies `⊤` with the
open complement of `{x}` (since `{x}` has measure zero). But `x ∈ ⊤` while `x ∉ {x}ᶜ`,
so no evaluation point respects this identification. -/
theorem ran_has_no_points
    (hfit : SigmaCongr.IsFitted (Opens (ℕ → Bool))) (x : ℕ → Bool) :
    ¬ PointLivesIn x (ran cantorValuation) := by
  intro h
  have hrel := ran_rel_top_openCompl hfit x
  exact not_mem_openCompl x ((h ⊤ (openCompl x) hrel).mp trivial)

end CantorSpace
