/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Measure.Invariance
import LocaleLean.Random

/-! # The sublocale of almost everywhere equality

For a Borel measure `μ`, possibly infinite, `aeSub μ` identifies two opens
when they agree almost everywhere. If `μ` is finite and the space is
fitted, this is Simpson's random sublocale `Ran μ` (`aeSub_eq_ran`).

It loses no measure on any open set (`outerSub_aeSub_inf`), and it lies
inside the sublocale spanned by any set that meets every closed set of
positive measure (`aeSub_le_ofSet`). So however many sets of this kind
are chosen, disjoint or not, their sublocales have an intersection of full
measure.
-/

open scoped ENNReal
open TopologicalSpace MeasureTheory SigmaSublocale

namespace SigmaValuation
variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  (μ : Measure X)

/-- Opens are identified when they agree almost everywhere. -/
def aeSub : SigmaSublocale (Opens X) where
  rel U V := ∀ᵐ x ∂μ, x ∈ U ↔ x ∈ V
  equiv := ⟨fun _ => .of_forall fun _ => Iff.rfl, fun h => h.mono fun _ => Iff.symm,
    fun h k => by filter_upwards [h, k] with x a b using a.trans b⟩
  inf_congr h k := by filter_upwards [h, k] with x a b using and_congr a b
  σSup_congr h := by
    filter_upwards [ae_all_iff.mpr h] with x a
    rw [mem_σSup, mem_σSup]
    exact exists_congr a

omit [BorelSpace X] in
theorem aeSub_rel {U V : Opens X} : (aeSub μ).rel U V ↔ ∀ᵐ x ∂μ, x ∈ U ↔ x ∈ V := Iff.rfl

omit [BorelSpace X] in
/-- Its open neighbourhoods are the opens with null complement. -/
theorem aeSub_le_openSub {U : Opens X} : aeSub μ ≤ openSub U ↔ ∀ᵐ x ∂μ, x ∈ U := by
  constructor
  · intro h
    exact (h ⊤ U (by change ⊤ ⊓ U = U ⊓ U; rw [top_inf_eq, inf_idem])).mono
      fun x k => k.mp trivial
  · intro h V W (e : V ⊓ U = W ⊓ U)
    filter_upwards [h] with x hx
    have k : x ∈ V ⊓ U ↔ x ∈ W ⊓ U := by rw [e]
    exact ⟨fun v => (k.mp ⟨v, hx⟩).1, fun w => (k.mpr ⟨w, hx⟩).1⟩

omit [BorelSpace X] in
theorem aeSub_restrict_le (S : Set X) : aeSub (μ.restrict S) ≤ aeSub μ :=
  fun _ _ h => ae_restrict_of_ae h

/-- Restricting the measure to an open set stays inside that open set. -/
theorem aeSub_restrict_le_openSub (U : Opens X) :
    aeSub (μ.restrict U) ≤ openSub U :=
  (aeSub_le_openSub _).mpr (ae_restrict_mem U.isOpen.measurableSet)

/-- **No open set loses measure** on passing to `aeSub μ`. -/
theorem outerSub_aeSub_inf (U : Opens X) :
    (ofMeasure μ).outerSub (aeSub μ ⊓ openSub U) = μ U := by
  refine le_antisymm (outerSub_le_of_le _ inf_le_right) ?_
  refine le_trans ?_ (outerSub_mono _
    (le_inf (aeSub_restrict_le μ U) (aeSub_restrict_le_openSub μ U)))
  refine le_iInf₂ fun V hV => measure_mono_ae ?_
  exact (ae_restrict_iff' U.isOpen.measurableSet).mp ((aeSub_le_openSub _).mp hV)

omit [BorelSpace X] in
/-- A set that meets every closed set of positive measure spans a
sublocale containing `aeSub μ`. -/
theorem aeSub_le_ofSet (fit : IsFitted (Opens X)) {S : Set X}
    (full : ∀ C, IsClosed C → Disjoint C S → μ C = 0) : aeSub μ ≤ ofSet S := by
  refine fit _ _ fun U hU => (aeSub_le_openSub μ).mpr ?_
  exact full _ U.isOpen.isClosed_compl
    (Set.disjoint_compl_left_iff_subset.mpr (ofSet_le_openSub.mp hU))

/-- For a finite measure on a fitted space, `aeSub μ` is the random
sublocale. -/
theorem aeSub_eq_ran (fit : IsFitted (Opens X)) [IsFiniteMeasure μ]
    [IsFiniteValuation (ofMeasure μ)] : aeSub μ = Random.ran (ofMeasure μ) := by
  apply le_antisymm
  · refine fit _ _ fun U hU => (aeSub_le_openSub μ).mpr ?_
    have h := (Random.ran_le_openSub_iff _ fit U).mp hU
    exact (ae_iff_measure_eq U.isOpen.measurableSet.nullMeasurableSet).mpr h
  · apply SigmaSublocale.sInf_le
    have h := outerSub_aeSub_inf μ ⊤
    rwa [← ofSet_open, Opens.coe_top, ofSet_univ, inf_top_eq] at h

end SigmaValuation
