/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LocaleLean.Measure.SigmaValuation
import LocaleLean.OpenFilter
import LocaleLean.Fitted

/-!
# Outer measure on filters and sublocales

Given a σ-valuation `μ` on a σ-frame `O(X)`, we define:

- The **outer measure on filters** `μ°(F) = ⨅ {μ(U) | U ∈ F}` (Simpson, Section 5).
- The **outer measure on sublocales** `μ*(Y) = μ°(N(Y)) = ⨅ {μ(U) | Y ≤ openSub U}`.

## Main definitions

* `SigmaValuation.outerFilter μ F` — `μ°(F) = ⨅ U with F.mem U, μ U`
* `SigmaValuation.outerSub μ Y` — `μ*(Y) = μ°(N(Y))`

## References

* [A. Simpson, *Measure, Randomness, and Sublocales*][simpson2011], Section 5
-/

universe u

open SigmaCompleteLattice SigmaCongr OpenFilter ENNReal

namespace SigmaValuation

variable {α : Type u} [SigmaFrame α]

/-! ### Outer measure on filters -/

/-- The outer measure on filters: `μ°(F) = ⨅ {μ(U) | F.mem U}`. -/
noncomputable def outerFilter (μ : SigmaValuation α) (F : OpenFilter α) : ℝ≥0∞ :=
  iInf fun (U : α) => iInf fun (_ : F.mem U) => μ.toFun U

/-- `μ°` is antitone: `F ≤ G → μ°(F) ≤ μ°(G)`. -/
theorem outerFilter_mono (μ : SigmaValuation α) {F G : OpenFilter α}
    (h : F ≤ G) : outerFilter μ F ≤ outerFilter μ G := by
  apply le_iInf₂; intro U hG
  exact le_trans (iInf₂_le U (h U hG)) (le_refl _)

/-- `μ°` on a principal filter: `μ°(↑U) = μ(U)`. -/
theorem outerFilter_principalFilter (μ : SigmaValuation α) (U : α) :
    outerFilter μ (principalFilter U) = μ U := by
  apply le_antisymm
  · exact iInf₂_le U (le_refl U)
  · apply le_iInf₂; intro V (hV : U ≤ V); exact μ.mono hV

/-! ### Outer measure on sublocales -/

/-- The outer measure on sublocales: `μ*(Y) = μ°(N(Y))`. -/
noncomputable def outerSub (μ : SigmaValuation α) (Y : SigmaCongr α) : ℝ≥0∞ :=
  outerFilter μ (neighFilter Y)

/-- `μ*` is monotone: `Y ≤ Z → μ*(Y) ≤ μ*(Z)`.
Smaller sublocales have more open neighbourhoods, smaller infimum. -/
theorem outerSub_mono (μ : SigmaValuation α) {Y Z : SigmaCongr α}
    (h : Y ≤ Z) : outerSub μ Y ≤ outerSub μ Z :=
  outerFilter_mono μ (neighFilter_mono h)

/-- `μ*(openSub U) = μ(U)`: outer measure agrees with μ on opens. -/
theorem outerSub_openSub (μ : SigmaValuation α) (U : α) :
    outerSub μ (openSub U) = μ U := by
  change outerFilter μ (neighFilter (openSub U)) = μ U
  have : neighFilter (openSub U) = principalFilter U := by
    ext V; exact neighFilter_openSub U V
  rw [this]; exact outerFilter_principalFilter μ U

/-- `μ*(⊤) = μ(⊤)`. -/
theorem outerSub_top (μ : SigmaValuation α) : outerSub μ ⊤ = μ ⊤ := by
  show outerSub μ ⊤ = μ ⊤
  have h : openSub (⊤ : α) = (⊤ : SigmaCongr α) :=
    le_antisymm openSub_top_le le_openSub_top
  calc outerSub μ ⊤ = outerSub μ (openSub ⊤) := by rw [h]
    _ = μ ⊤ := outerSub_openSub μ ⊤

/-- `μ*(⊥) = 0`. -/
theorem outerSub_bot (μ : SigmaValuation α) : outerSub μ ⊥ = 0 := by
  have h : openSub (⊥ : α) = (⊥ : SigmaCongr α) :=
    le_antisymm le_openSub_bot openSub_bot_le
  calc outerSub μ ⊥ = outerSub μ (openSub ⊥) := by rw [h]
    _ = μ ⊥ := outerSub_openSub μ ⊥
    _ = 0 := μ.map_bot

/-- `μ*(Y) ≤ μ(U)` for any open neighbourhood `U` of `Y`. -/
theorem outerSub_le_of_le (μ : SigmaValuation α) {Y : SigmaCongr α}
    {U : α} (h : Y ≤ openSub U) : outerSub μ Y ≤ μ U := by
  change outerFilter μ (neighFilter Y) ≤ _
  exact iInf₂_le U h

/-- `μ*(Y) ≤ μ(⊤)` for any sublocale. -/
theorem outerSub_le_top (μ : SigmaValuation α) (Y : SigmaCongr α) :
    outerSub μ Y ≤ μ ⊤ :=
  outerSub_le_of_le μ (le_trans (le_top (a := Y)) le_openSub_top)

end SigmaValuation
