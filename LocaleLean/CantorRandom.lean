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
open SigmaSublocale SigmaValuation Random

namespace CantorSpace

/-! ### Points living in sublocales -/

/-- A spatial point `x` *lives in* a σ-sublocale `Y` of a topological space if the
evaluation `U ↦ (x ∈ U)` respects the congruence `Y`: whenever `Y` identifies two
opens `U` and `V`, then `x ∈ U ↔ x ∈ V`. -/
def PointLivesIn {α : Type u} [TopologicalSpace α] (x : α) (Y : SigmaSublocale (Opens α)) : Prop :=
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

/-- The open complement of a singleton is a full-measure sublocale. -/
theorem openSub_openCompl_mem_fullMeasureSet (x : ℕ → Bool) :
    openSub (openCompl x) ∈ fullMeasureSet cantorValuation := by
  change outerSub cantorValuation (openSub (openCompl x)) = cantorValuation ⊤
  rw [outerSub_openSub, cantorValuation_openCompl,
      SigmaValuation.IsProbabilityValuation.measure_top]

/-- `Ran(λ)` identifies `⊤` with the open complement of any singleton.

This follows directly from the definition of `ran` as `sInf(fullMeasureSet)`:
since `openSub(openCompl x)` has full measure, `ran ≤ openSub(openCompl x)`,
and `openSub(openCompl x)` trivially identifies `⊤` with `openCompl x`. -/
theorem ran_rel_top_openCompl (x : ℕ → Bool) :
    (ran cantorValuation).rel ⊤ (openCompl x) := by
  -- ran ≤ openSub(openCompl x) since openSub(openCompl x) has full measure
  have hle : ran cantorValuation ≤ openSub (openCompl x) :=
    SigmaSublocale.sInf_le (openSub_openCompl_mem_fullMeasureSet x)
  -- openSub(openCompl x) identifies ⊤ and openCompl x
  -- openSub(openCompl x).rel ⊤ (openCompl x) is: ⊤ ⊓ openCompl x = openCompl x ⊓ openCompl x
  have : (openSub (openCompl x)).rel ⊤ (openCompl x) := by
    change ⊤ ⊓ openCompl x = openCompl x ⊓ openCompl x
    rw [top_inf_eq, inf_idem]
  exact hle ⊤ (openCompl x) this

/-- **Example 6.5** (Simpson): No spatial point lives in `Ran(λ)` on Cantor space.

For any `x : ℕ → Bool`, the sublocale `Ran(cantorValuation)` identifies `⊤` with the
open complement of `{x}` (since `{x}` has measure zero). But `x ∈ ⊤` while `x ∉ {x}ᶜ`,
so no evaluation point respects this identification.

Note: this proof does NOT require fittedness (`IsFitted`). The key observation is that
`ran ≤ openSub(openCompl x)` follows directly from `sInf_le`, bypassing `ran_rel_iff`. -/
theorem ran_has_no_points (x : ℕ → Bool) :
    ¬ PointLivesIn x (ran cantorValuation) := by
  intro h
  exact not_mem_openCompl x ((h ⊤ (openCompl x) (ran_rel_top_openCompl x)).mp trivial)

end CantorSpace
