/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Measure.MeasureCongr
import LocaleLean.CantorSpace
import LocaleLean.SigmaSublocale.OfSet
import Mathlib.MeasureTheory.Measure.Regular

/-! # Symmetries and the outer measure of a set of points

A map with a measure-preserving inverse preserves the outer measure of
every σ-sublocale. This half of Simpson's Example 4.7 needs neither
fittedness nor finiteness.

For an outer regular Borel measure, the sublocale spanned by *any* set
`S` has outer measure `μ S`. On a fitted space the sublocale measure is
modular, so two sets fail to be additive by exactly the measure of the
overlap of their sublocales.
-/

open scoped ENNReal
open TopologicalSpace MeasureTheory SigmaSublocale

namespace SigmaValuation

section Pullback
variable {A B : Type*} [SigmaFrame A] [SigmaFrame B]
  {μ : SigmaValuation A} {ν : SigmaValuation B}

/-- Measure preservation on opens bounds the measure of an inverse image. -/
theorem outerSub_pullback_le (f : A →σ B) (hf : ∀ u, ν (f u) = μ u) (Z : SigmaSublocale A) :
    ν.outerSub (pullback f Z) ≤ μ.outerSub Z := by
  apply le_iInf₂
  intro u (hu : Z ≤ openSub u)
  refine (ν.outerSub_le_of_le ?_).trans_eq (hf u)
  rw [← pullback_openSub]
  exact pullback_mono f hu

/-- An invertible measure-preserving map preserves the measure of every
sublocale. -/
theorem outerSub_pullback_eq (f : A →σ B) (g : B →σ A) (hf : ∀ u, ν (f u) = μ u)
    (gf : ∀ u, g (f u) = u) (fg : ∀ v, f (g v) = v) (Z : SigmaSublocale A) :
    ν.outerSub (pullback f Z) = μ.outerSub Z := by
  refine le_antisymm (outerSub_pullback_le f hf Z) ?_
  have e : g.comp f = SigmaFrameHom.id := by
    ext u : 1
    exact gf u
  calc μ.outerSub Z = μ.outerSub (pullback g (pullback f Z)) := by
        rw [← pullback_comp, e, pullback_id]
    _ ≤ ν.outerSub (pullback f Z) :=
        outerSub_pullback_le g (fun v => by rw [← hf, fg]) _

end Pullback

section Overlap
variable {A : Type*} [SigmaFrame A] (μ : SigmaValuation A) (fit : IsFitted A)
  {ι : Type*} (Z : ι → SigmaSublocale A)
include fit

theorem outerSub_finset_sup_le (s : Finset ι) :
    μ.outerSub (s.sup Z) ≤ ∑ i ∈ s, μ.outerSub (Z i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sup_empty, outerSub_bot]; exact zero_le
  | insert a s ha ih =>
    rw [Finset.sup_insert, Finset.sum_insert ha]
    exact (le_self_add.trans_eq (outerSub_modular μ fit _ _).symm).trans (add_le_add le_rfl ih)

/-- Finite additivity only needs the overlaps to have measure zero. -/
theorem outerSub_finset_sup (null : Pairwise fun i j => μ.outerSub (Z i ⊓ Z j) = 0)
    (s : Finset ι) : μ.outerSub (s.sup Z) = ∑ i ∈ s, μ.outerSub (Z i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sup_empty, outerSub_bot, Finset.sum_empty]
  | insert a s ha ih =>
    have z : μ.outerSub (Z a ⊓ s.sup Z) = 0 := by
      rw [Finset.sup_inf_distrib_left]
      refine le_antisymm ((outerSub_finset_sup_le μ fit _ s).trans_eq ?_) zero_le
      exact Finset.sum_eq_zero fun i hi => null fun e => ha (e ▸ hi)
    rw [Finset.sup_insert, Finset.sum_insert ha, ← ih, outerSub_modular μ fit, z, add_zero]

end Overlap

section Sets
variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  (μ : Measure X) [μ.OuterRegular]

/-- The sublocale spanned by an arbitrary set has the outer measure of
that set. No measurability is assumed. -/
theorem outerSub_ofSet (S : Set X) : (ofMeasure μ).outerSub (ofSet S) = μ S := by
  apply le_antisymm
  · rw [S.measure_eq_iInf_isOpen μ]
    exact le_iInf₂ fun U hU => le_iInf fun o =>
      outerSub_le_of_le (U := (⟨U, o⟩ : Opens X)) _ (ofSet_le_openSub.mpr hU)
  · exact le_iInf₂ fun U hU => measure_mono (ofSet_le_openSub.mp hU)

/-- The overlap of the sublocales carries exactly the mass by which two
sets, disjoint or not, exceed their union. -/
theorem outerSub_ofSet_inf (fit : IsFitted (Opens X)) (S T : Set X) :
    μ S + μ T = μ (S ∪ T) + (ofMeasure μ).outerSub (ofSet S ⊓ ofSet T) := by
  simpa only [← ofSet_union, outerSub_ofSet] using
    outerSub_modular (ofMeasure μ) fit (ofSet S) (ofSet T)

/-- Null overlaps force countable superadditivity, hence additivity, of
the measure on arbitrary sets. -/
theorem tsum_le_of_null_overlaps (fit : IsFitted (Opens X)) {ι : Type*} (S : ι → Set X)
    (null : Pairwise fun i j => (ofMeasure μ).outerSub (ofSet (S i) ⊓ ofSet (S j)) = 0) :
    ∑' i, μ (S i) ≤ μ (⋃ i, S i) := by
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun s => ?_
  simp only [← outerSub_ofSet μ]
  rw [← outerSub_finset_sup _ fit (fun i => ofSet (S i)) null]
  exact outerSub_mono _ (Finset.sup_le fun i _ => ofSet_mono (Set.subset_iUnion S i))

end Sets
end SigmaValuation
