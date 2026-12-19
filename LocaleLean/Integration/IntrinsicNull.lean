/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.NullStructure
import LocaleLean.Integration.Product

/-! # Which sublocales can carry a probability law?

On a fitted space with a faithful finite valuation, zero outer mass is
equivalent to the absence of any probability valuation on the sublocale
itself. This asks about all laws on its opens, with no prior domination
or compatibility requirement.
-/

open scoped ENNReal
namespace Random
open SigmaValuation SigmaSublocale
noncomputable section
variable {X : Type*} [SigmaFrame X] (μ : SigmaValuation X) [IsFiniteValuation μ]
  (fit : IsFitted X) (Z : SigmaSublocale X)

/-- The restricted valuation, descended to the sublocale's own opens. -/
def onSublocale : SigmaValuation Z.Quotient :=
  (restrictedMeasure μ fit Z).descend Z fun _ _ e => congrArg μ.outerSub (relativeOpen_congr Z e)

omit [IsFiniteValuation μ] in
theorem onSublocale_top : onSublocale μ fit Z ⊤ = μ.outerSub Z := by
  change μ.outerSub (openSub ⊤ ⊓ Z) = _
  rw [openSub_top, top_inf_eq]

instance : IsFiniteValuation (onSublocale μ fit Z) :=
  ⟨by rw [onSublocale_top]; exact ne_top_of_le_ne_top (μ.measure_ne_top _) (μ.outerSub_le_top Z)⟩

/-- Normalize the restriction to a positive sublocale. -/
def conditional : SigmaValuation Z.Quotient where
  toFun U := onSublocale μ fit Z U * (μ.outerSub Z)⁻¹
  map_bot' := by simp
  monotone' _ _ h := mul_le_mul_left ((onSublocale μ fit Z).mono h) _
  modular' U V := by rw [← add_mul, ← add_mul, SigmaValuation.modular]
  σcontinuous' f hf := by rw [SigmaValuation.σcontinuous _ hf, ENNReal.iSup_mul]

theorem conditional_probability (h : μ.outerSub Z ≠ 0) :
    IsProbabilityValuation (conditional μ fit Z) := by
  constructor
  change onSublocale μ fit Z ⊤ * (μ.outerSub Z)⁻¹ = 1
  rw [onSublocale_top]
  exact ENNReal.mul_inv_cancel h (ne_top_of_le_ne_top (μ.measure_ne_top _) (μ.outerSub_le_top Z))

/-- Any law carried by Z assigns its entire mass to Z when mapped to X. -/
theorem map_mk_outer (ν : SigmaValuation Z.Quotient) :
    (ν.map (SigmaSublocale.Quotient.mkHom Z)).outerSub Z = ν ⊤ := by
  refine le_antisymm ((SigmaValuation.outerSub_le_top _ _).trans_eq ?_) ?_
  · rw [map_apply, SigmaFrameHom.map_top]
  · apply _root_.le_iInf₂
    intro U h
    have e : SigmaSublocale.Quotient.mk Z ⊤ = SigmaSublocale.Quotient.mk Z U :=
      SigmaSublocale.Quotient.mk_eq_mk.mpr (h ⊤ U (by
        change ⊤ ⊓ U = U ⊓ U
        rw [top_inf_eq, inf_idem]))
    exact (congrArg ν e).le

include fit in
theorem null_iff_no_finite_law (faith : IsFaithful μ) :
    μ.outerSub Z = 0 ↔ ∀ ν : SigmaValuation Z.Quotient, IsFiniteValuation ν → ν ⊤ = 0 := by
  constructor
  · intro hz ν hν
    let π := SigmaSublocale.Quotient.mkHom Z
    have : IsFiniteValuation (ν.map π) := ⟨by
      rw [map_apply, SigmaFrameHom.map_top]
      exact hν.measure_top_lt_top⟩
    exact (map_mk_outer Z ν).symm.trans (null_of_faithful μ fit (ν.map π) faith hz)
  · intro h
    exact (onSublocale_top μ fit Z).symm.trans (h _ inferInstance)

include fit in
/-- This characterization of nullity involves no reference law on the right. -/
theorem null_iff_no_probability (faith : IsFaithful μ) :
    μ.outerSub Z = 0 ↔ ¬ ∃ ν : SigmaValuation Z.Quotient, IsProbabilityValuation ν := by
  constructor
  · rintro hz ⟨ν, h⟩
    exact one_ne_zero (h.measure_top.symm.trans
      ((null_iff_no_finite_law μ fit Z faith).mp hz ν inferInstance))
  · intro h
    by_contra bad
    exact h ⟨_, conditional_probability μ fit Z bad⟩

end
end Random
