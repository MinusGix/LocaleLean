/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LocaleLean.Measure.MeasureCongr

/-!
# Random σ-sublocales (MRS Section 6)

For a finite measure `μ` on a fitted σ-locale `X` with `μ(X) = M`, the set
`{Y ∈ S(X) | μ*(Y) = M}` is a filter on `S(X)`. Its meet `Ran(μ)` is the
smallest σ-sublocale of measure `M` — the *random σ-sublocale*.

## References

* [A. Simpson, *Measure, Randomness, and Sublocales*][simpson2011], Section 6
-/

universe u

open SigmaCompleteLattice SigmaCongr OpenFilter ENNReal SigmaValuation

namespace Random

variable {α : Type u} [SigmaFrame α] (μ : SigmaValuation α)

/-! ### The full-measure set -/

/-- The set of full-measure sublocales: `{Y | μ*(Y) = μ(⊤)}`. -/
def fullMeasureSet : Set (SigmaCongr α) :=
  { Y | outerSub μ Y = μ ⊤ }

variable [IsFiniteValuation μ]

theorem top_mem_fullMeasureSet : (⊤ : SigmaCongr α) ∈ fullMeasureSet μ :=
  outerSub_top μ

theorem fullMeasureSet_upward {Y Z : SigmaCongr α}
    (hY : Y ∈ fullMeasureSet μ) (hle : Y ≤ Z) : Z ∈ fullMeasureSet μ :=
  le_antisymm ((outerSub_top μ) ▸ outerSub_mono μ le_top)
    (hY ▸ outerSub_mono μ hle)

theorem fullMeasureSet_inf (hfit : SigmaCongr.IsFitted α) {Y Z : SigmaCongr α}
    (hY : Y ∈ fullMeasureSet μ) (hZ : Z ∈ fullMeasureSet μ) :
    Y ⊓ Z ∈ fullMeasureSet μ := by
  have hmod := outerSub_modular μ hfit Y Z
  rw [hY, hZ] at hmod
  have hle_sup : outerSub μ (Y ⊔ Z) ≤ μ ⊤ := (outerSub_top μ) ▸ outerSub_mono μ le_top
  have hle_inf : outerSub μ (Y ⊓ Z) ≤ μ ⊤ := (outerSub_top μ) ▸ outerSub_mono μ le_top
  show outerSub μ (Y ⊓ Z) = μ ⊤
  by_contra h
  have hlt : outerSub μ (Y ⊓ Z) < μ ⊤ := lt_of_le_of_ne hle_inf h
  have hne : outerSub μ (Y ⊔ Z) ≠ ⊤ :=
    ne_top_of_le_ne_top IsFiniteValuation.measure_top_lt_top hle_sup
  exact lt_irrefl (μ ⊤ + μ ⊤) (calc
    μ ⊤ + μ ⊤ = outerSub μ (Y ⊔ Z) + outerSub μ (Y ⊓ Z) := hmod
    _ < μ ⊤ + μ ⊤ := ENNReal.add_lt_add_of_le_of_lt hne hle_sup hlt)

theorem fullMeasureSet_directed (hfit : SigmaCongr.IsFitted α) :
    DirectedOn (· ≥ ·) (fullMeasureSet μ) :=
  fun Y hY Z hZ => ⟨Y ⊓ Z, fullMeasureSet_inf μ hfit hY hZ, inf_le_left, inf_le_right⟩

theorem fullMeasureSet_nonempty : (fullMeasureSet μ).Nonempty :=
  ⟨⊤, top_mem_fullMeasureSet μ⟩

/-! ### Definition of Ran(μ) -/

/-- `Ran(μ) = sInf {Y | μ*(Y) = μ(⊤)}`: the smallest full-measure sublocale. -/
noncomputable def ran : SigmaCongr α := InfSet.sInf (fullMeasureSet μ)

/-! ### Theorem 2.1: μ*(Ran(μ)) = M -/

theorem ran_measure (hfit : SigmaCongr.IsFitted α) : outerSub μ (ran μ) = μ ⊤ := by
  have hcocon := outerSubValuation_isCocontinuousOnFinite μ hfit
    (fullMeasureSet μ)
    (fullMeasureSet_directed μ hfit)
    (fullMeasureSet_nonempty μ)
    ⟨⊤, top_mem_fullMeasureSet μ, by show outerSub μ ⊤ < ⊤; rw [outerSub_top]; exact measure_lt_top μ ⊤⟩
  -- hcocon unfolds to: outerSub(sInf C) = ⨅ Y ∈ C, outerSub Y
  change outerSub μ (InfSet.sInf (fullMeasureSet μ)) = μ ⊤
  change outerSub μ (InfSet.sInf (fullMeasureSet μ)) =
    ⨅ Y ∈ fullMeasureSet μ, outerSub μ Y at hcocon
  rw [hcocon]
  -- ⨅ Y ∈ {Y | outerSub Y = M}, outerSub Y = M
  apply le_antisymm
  · calc ⨅ Y ∈ fullMeasureSet μ, outerSub μ Y
        ≤ outerSub μ ⊤ := iInf₂_le ⊤ (top_mem_fullMeasureSet μ)
      _ = μ ⊤ := outerSub_top μ
  · apply _root_.le_iInf; intro Y; apply _root_.le_iInf
    intro (hY : outerSub μ Y = μ ⊤); exact hY.symm.le

/-! ### Corollary 2: Ran(μ) ≤ openSub W ↔ μ(W) = M -/

theorem ran_le_openSub_iff (hfit : SigmaCongr.IsFitted α) (W : α) :
    ran μ ≤ openSub W ↔ μ W = μ ⊤ := by
  constructor
  · intro h
    apply le_antisymm (μ.le_map_top W)
    calc μ ⊤ = outerSub μ (ran μ) := (ran_measure μ hfit).symm
      _ ≤ outerSub μ (openSub W) := outerSub_mono μ h
      _ = μ W := outerSub_openSub μ W
  · intro h
    exact SigmaCongr.sInf_le (show openSub W ∈ fullMeasureSet μ by
      show outerSub μ (openSub W) = μ ⊤; rw [outerSub_openSub]; exact h)

/-! ### Ran(μ) = sInf {openSub W | μ(W) = M} -/

theorem ran_eq_sInf_openSub (hfit : SigmaCongr.IsFitted α) :
    ran μ = InfSet.sInf { Y | ∃ W, μ W = μ ⊤ ∧ openSub W = Y } := by
  apply le_antisymm
  · apply SigmaCongr.le_sInf; intro Y hY
    obtain ⟨W, hW, rfl⟩ := hY
    exact (ran_le_openSub_iff μ hfit W).mpr hW
  · apply SigmaCongr.le_sInf; intro Y hY
    apply hfit Y; intro W hYW
    have : μ W = μ ⊤ := le_antisymm (μ.le_map_top W)
      (calc μ ⊤ = outerSub μ Y := hY.symm
        _ ≤ outerSub μ (openSub W) := outerSub_mono μ hYW
        _ = μ W := outerSub_openSub μ W)
    exact SigmaCongr.sInf_le ⟨W, this, rfl⟩

/-! ### Prop 6.1: congruence characterization -/

/-- **Prop 6.1**: `U =_{Ran(μ)} V ↔ μ(U) = μ(U ⊓ V) ∧ μ(V) = μ(U ⊓ V)`. -/
theorem ran_rel_iff (hfit : SigmaCongr.IsFitted α) (U V : α) :
    (ran μ).rel U V ↔ (μ U = μ (U ⊓ V) ∧ μ V = μ (U ⊓ V)) := by
  sorry

/-! ### Prop 6.3 + Def 6.4 -/

/-- A measure is *faithful* if `U ≤ V → μ(U) = μ(V) → U = V`. -/
def IsFaithful : Prop := ∀ U V : α, U ≤ V → μ U = μ V → U = V

/-- **Prop 6.3**: `Ran(μ) = ⊤ ↔ μ is faithful`. -/
theorem ran_eq_top_iff (hfit : SigmaCongr.IsFitted α) :
    ran μ = ⊤ ↔ IsFaithful μ := by
  sorry

/-- X is *random* (Def 6.4) if `Ran(μ) = ⊤`. -/
def IsRandom : Prop := ran μ = ⊤

end Random
