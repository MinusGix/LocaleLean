/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Measure.Invariance
import LocaleLean.CantorRandom
import LocaleLean.Regularity
import Mathlib.Analysis.Normed.Affine.MazurUlam
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Topology.Algebra.Module.Cardinality

/-! # An isometry-invariant measure on every part of Euclidean space

This is Example 4.7 of Simpson, *Measure, Randomness, and Sublocales*.

Lebesgue measure on the opens of a Euclidean space `E` extends to a
σ-continuous valuation `volumeSub` on all σ-sublocales of `E`.

* `volumeSub_isometry`: it is invariant under every isometry.
* `volumeSub_ofSet`: every subset of `E` spans a sublocale, whose measure
  is the Lebesgue outer measure of the subset. In particular it is the
  usual value on measurable sets.
* `exists_positive_overlap`: if countably many pieces can be moved by
  isometries to cover a set of larger measure, then two of the pieces
  overlap, as sublocales, in positive measure. This is why neither
  Vitali's construction nor Banach–Tarski contradicts invariance.
* `rational_overlap`: the points with rational coordinates and their
  complement overlap in a nonempty sublocale, with no points and
  measure zero.

`LocaleLean.Measure.Vitali` carries out Vitali's construction.
Banach–Tarski itself is not proved here.
-/

open scoped ENNReal
open TopologicalSpace MeasureTheory SigmaSublocale SigmaValuation
noncomputable section

namespace Euclidean
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [MeasurableSpace E] [BorelSpace E] in
theorem fitted : IsFitted (Opens E) :=
  have : ProperSpace E := FiniteDimensional.proper_real E
  RegularFitted.isFitted_opens

variable (E) in
/-- Lebesgue measure on opens. -/
def volumeOpens : SigmaValuation (Opens E) := ofMeasure volume

variable (E) in
/-- Lebesgue measure on all σ-sublocales of `E`. -/
def volumeSub : SigmaValuation (SigmaSublocale (Opens E)) :=
  outerSubValuation (volumeOpens E) fitted

@[simp] theorem volumeSub_openSub (U : Opens E) : volumeSub E (openSub U) = volume (U : Set E) :=
  outerSub_openSub _ U

/-- The measure of an arbitrary subset, regarded as a sublocale. -/
@[simp] theorem volumeSub_ofSet (S : Set E) : volumeSub E (ofSet S) = volume S :=
  outerSub_ofSet volume S

/-- An isometry preserves Lebesgue measure. By the Mazur–Ulam theorem it
is affine, so it is a linear isometry followed by a translation. -/
theorem measurePreserving (e : E ≃ᵢ E) : MeasurePreserving e volume volume := by
  let a := e.toRealAffineIsometryEquiv
  have h : (e : E → E) = (fun x => x + e 0) ∘ a.linearIsometryEquiv := by
    funext x
    have k := a.map_vadd 0 x
    rw [vadd_eq_add, add_zero, vadd_eq_add] at k
    exact k
  rw [h]
  exact (measurePreserving_add_right volume (e 0)).comp a.linearIsometryEquiv.measurePreserving

/-- The inverse image of a sublocale under an isometry. -/
def move (e : E ≃ᵢ E) (Z : SigmaSublocale (Opens E)) : SigmaSublocale (Opens E) :=
  pullback (comapHom (e.toHomeomorph : C(E, E))) Z

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- On subsets this is the ordinary inverse image. -/
theorem move_ofSet (e : E ≃ᵢ E) (S : Set E) : move e (ofSet S) = ofSet (e ⁻¹' S) :=
  pullback_ofSet e.toHomeomorph S

/-- **Example 4.7** (Simpson). The measure on all sublocales is invariant
under every isometry of Euclidean space. -/
theorem volumeSub_isometry (e : E ≃ᵢ E) (Z : SigmaSublocale (Opens E)) :
    volumeSub E (move e Z) = volumeSub E Z := by
  refine outerSub_pullback_eq (comapHom (e.toHomeomorph : C(E, E)))
    (comapHom (e.symm.toHomeomorph : C(E, E))) (fun U => ?_) (fun U => ?_) (fun U => ?_) Z
  · exact (measurePreserving e).measure_preimage U.isOpen.measurableSet.nullMeasurableSet
  · apply Opens.ext
    ext x
    change e (e.symm x) ∈ U ↔ x ∈ U
    rw [e.apply_symm_apply]
  · apply Opens.ext
    ext x
    change e.symm (e x) ∈ U ↔ x ∈ U
    rw [e.symm_apply_apply]

theorem volume_image (e : E ≃ᵢ E) (S : Set E) : volume (e '' S) = volume S := by
  have h := volumeSub_isometry e (ofSet (e '' S))
  rwa [move_ofSet, volumeSub_ofSet, volumeSub_ofSet, e.injective.preimage_image, eq_comm] at h

/-- The defect of additivity of two sets is the measure of the overlap of
their sublocales. -/
theorem volume_add_volume (S T : Set E) :
    volume S + volume T = volume (S ∪ T) + volumeSub E (ofSet S ⊓ ofSet T) :=
  outerSub_ofSet_inf volume fitted S T

/-- Suppose countably many pieces can be moved to cover more measure than
they started with. Then two different pieces overlap in a sublocale of
positive measure. The pieces may be disjoint as sets. -/
theorem exists_positive_overlap {ι : Type*} [Countable ι] (A : ι → Set E) (g : ι → E ≃ᵢ E)
    (gain : volume (⋃ i, A i) < volume (⋃ i, g i '' A i)) :
    ∃ i j, i ≠ j ∧ 0 < volumeSub E (ofSet (A i) ⊓ ofSet (A j)) := by
  by_contra! none
  have null : Pairwise fun i j => (ofMeasure volume).outerSub (ofSet (A i) ⊓ ofSet (A j)) = 0 :=
    fun i j ne => le_antisymm (none i j ne) zero_le
  refine gain.not_ge ?_
  calc volume (⋃ i, g i '' A i) ≤ ∑' i, volume (g i '' A i) := measure_iUnion_le _
    _ = ∑' i, volume (A i) := by simp only [volume_image]
    _ ≤ volume (⋃ i, A i) := tsum_le_of_null_overlaps volume fitted A null

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- The overlap of disjoint sets contains no point. -/
theorem overlap_no_points {S T : Set E} (h : Disjoint S T) (x : E) :
    ¬ CantorSpace.PointLivesIn x (ofSet S ⊓ ofSet T) := by
  intro k
  have l : ofSet {x} ≤ ofSet S ⊓ ofSet T := ofSet_le_iff.mpr fun y hy => by
    rw [Set.mem_singleton_iff.mp hy]
    exact k
  exact h.le_bot (singleton_le_inf.mp l)

/-! ### Rational points in ℝⁿ -/

/-- The points with rational coordinates. -/
def rationalPoints (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  Set.range fun q : Fin n → ℚ => WithLp.toLp 2 fun i => (q i : ℝ)

theorem rationalPoints_countable (n : ℕ) : (rationalPoints n).Countable :=
  Set.countable_range _

theorem rationalPoints_dense (n : ℕ) : Dense (rationalPoints n) := by
  have d : DenseRange fun q : Fin n → ℚ => fun i => (q i : ℝ) :=
    DenseRange.piMap fun _ => Rat.denseRange_cast
  exact (EuclideanSpace.equiv (Fin n) ℝ).symm.surjective.denseRange.comp d
    (EuclideanSpace.equiv (Fin n) ℝ).symm.continuous

/-- In positive dimension the rational points and their complement are
disjoint sets whose sublocales meet in a nonempty sublocale. It has no
points, and its measure is zero. -/
theorem rational_overlap (n : ℕ) [NeZero n] :
    let O := ofSet (rationalPoints n) ⊓ ofSet (rationalPoints n)ᶜ
    O ≠ ⊥ ∧ (∀ x, ¬ CantorSpace.PointLivesIn x O) ∧
      volumeSub (EuclideanSpace ℝ (Fin n)) O = 0 := by
  have count := rationalPoints_countable n
  refine ⟨ofSet_inf_ne_bot_of_dense (rationalPoints_dense n) (count.dense_compl ℝ),
    overlap_no_points disjoint_compl_right, le_antisymm ?_ zero_le⟩
  calc _ ≤ volumeSub (EuclideanSpace ℝ (Fin n)) (ofSet (rationalPoints n)) :=
        (volumeSub _).mono inf_le_left
    _ = 0 := by rw [volumeSub_ofSet, count.measure_zero]

end Euclidean
end
