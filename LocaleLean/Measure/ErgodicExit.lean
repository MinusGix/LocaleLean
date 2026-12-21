/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Measure.PointfreeZeroOne
import LocaleLean.Measure.ZeroOne

/-! # Ergodicity as a condition on opens

On a space the pointfree zero-one law agrees with the one for points. So a
measure-preserving map is ergodic exactly when the chance of staying `n`
steps in an open set tends to zero, for every open set of less than full
measure (`ergodic_iff_exits`). This condition can be stated for any
σ-frame.
-/

open scoped ENNReal
open TopologicalSpace MeasureTheory SigmaSublocale SigmaCompleteLattice

namespace SigmaValuation
variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] (μ : Measure X)

/-- **Ergodicity, on opens alone.** -/
theorem ergodic_iff_exits [SecondCountableTopology X] [IsFiniteMeasure μ] [μ.OuterRegular]
    (fit : IsFitted (Opens X)) {f : C(X, X)} (pres : MeasurePreserving f μ μ) :
    Ergodic f μ ↔ ∀ U : Opens X, μ U ≠ μ Set.univ →
      ⨅ n, μ ((Finset.range n).inf fun k => iterates (comapHom f) k U : Opens X) = 0 := by
  have : IsFiniteValuation (ofMeasure μ) := ⟨MeasureTheory.measure_ne_top μ _⟩
  rw [ergodic_iff μ fit pres, aeSub_eq_ran μ fit]
  exact (one_map_iff (μ := ofMeasure μ) fit (comapHom f)).symm

/-- The pointfree random part of a locally finite measure identifies opens
that agree almost everywhere. -/
theorem randomPart_ofMeasure [SecondCountableTopology X] [IsLocallyFiniteMeasure μ]
    (fit : IsFitted (Opens X)) : randomPart (ofMeasure μ) = aeSub μ := by
  have key (U : Opens X) : IsFull (ofMeasure μ) U ↔ ∀ᵐ x ∂μ, x ∈ U := by
    constructor
    · intro h
      obtain ⟨V, -, fin, cover⟩ := exists_open_exhaustion μ
      have null (n) : μ ((V n : Set X) \ U) = 0 := by
        have e := measure_inter_add_sdiff (μ := μ) (V n : Set X) U.isOpen.measurableSet
        have k : μ ((V n : Set X) ∩ U) = μ (V n) := h (V n) (fin n)
        rw [k] at e
        exact (ENNReal.add_right_inj (fin n)).mp (e.trans (add_zero _).symm)
      change μ {x | ¬ x ∈ U} = 0
      refine measure_mono_null (fun x hx => ?_) (measure_iUnion_null null)
      obtain ⟨n, hn⟩ := mem_σSup.mp (show x ∈ σSup V by rw [cover]; trivial)
      exact Set.mem_iUnion.mpr ⟨n, hn, hx⟩
    · intro h V _
      change μ ((V : Set X) ∩ U) = μ V
      refine measure_congr ?_
      filter_upwards [h] with x hx
      exact and_iff_left hx
  apply le_antisymm <;> refine fit _ _ fun U hU => ?_
  · exact (randomPart_le_openSub _ fit).mpr ((key U).mpr ((aeSub_le_openSub μ).mp hU))
  · exact (aeSub_le_openSub μ).mpr ((key U).mp ((randomPart_le_openSub _ fit).mp hU))

end SigmaValuation
