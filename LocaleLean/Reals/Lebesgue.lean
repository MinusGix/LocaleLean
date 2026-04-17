/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LocaleLean.Reals.Spatiality
import LocaleLean.CantorSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Lebesgue σ-valuation on 𝔏(ℝ)

The Banaschewski–Mulvey frame of reals carries the Lebesgue σ-valuation,
obtained by transporting Mathlib's `MeasureTheory.volume : Measure ℝ` through
the spatialization σ-frame hom `toOpens : Reals →σ Opens ℝ`.

This is the **second non-trivial worked example** of the MRS measure stack
(after Cantor space): a concrete `SigmaValuation` on a non-spatial-in-general
σ-frame, validating the framework in `LocaleLean/Measure/`.

## Main definitions

* `Reals.lebesgue` — the Lebesgue σ-valuation on `Reals`

## References

* [A. Simpson, *Measure, Randomness, and Sublocales*][simpson2011], §2
-/

universe u

namespace Reals

open MeasureTheory TopologicalSpace SigmaCompleteLattice

/-- The Lebesgue σ-valuation on the pointfree frame of reals `Reals`.

Defined by transporting Mathlib's `MeasureTheory.volume` (Lebesgue measure on
`ℝ`) through the spatialization σ-frame hom `toOpens : Reals →σ Opens ℝ`.
The four `SigmaValuation` axioms follow because `toOpens` preserves `⊥`, `⊓`,
`⊔`, and `σSup`, reducing each axiom to the corresponding measure-theoretic
fact about Lebesgue measure on opens of `ℝ`. -/
noncomputable def lebesgue : SigmaValuation Reals where
  toFun a := volume ((toOpens a : Opens ℝ) : Set ℝ)
  map_bot' := by
    change volume ((toOpens ⊥ : Opens ℝ) : Set ℝ) = 0
    rw [SigmaFrameHom.map_bot, Opens.coe_bot]
    exact measure_empty
  monotone' a b h :=
    measure_mono (SetLike.coe_subset_coe.mpr
      (SigmaFrameHomClass.monotone toOpens h))
  modular' a b := by
    change volume ((toOpens a : Opens ℝ) : Set ℝ) +
           volume ((toOpens b : Opens ℝ) : Set ℝ) =
         volume ((toOpens (a ⊔ b) : Opens ℝ) : Set ℝ) +
           volume ((toOpens (a ⊓ b) : Opens ℝ) : Set ℝ)
    rw [SigmaFrameHom.map_sup, SigmaFrameHom.map_inf, Opens.coe_sup, Opens.coe_inf]
    exact (measure_union_add_inter
      ((toOpens a : Opens ℝ) : Set ℝ) (toOpens b).2.measurableSet).symm
  σcontinuous' f hf := by
    rw [SigmaFrameHom.map_σSup]
    -- On `Opens ℝ`, σSup is the complete-lattice ⨆.
    change volume (((⨆ i, toOpens (f i)) : Opens ℝ) : Set ℝ) = _
    rw [Opens.coe_iSup]
    have h_mono : Monotone (fun i => ((toOpens (f i) : Opens ℝ) : Set ℝ)) :=
      fun _ _ h =>
        SetLike.coe_subset_coe.mpr (SigmaFrameHomClass.monotone toOpens (hf h))
    exact h_mono.measure_iUnion

end Reals
