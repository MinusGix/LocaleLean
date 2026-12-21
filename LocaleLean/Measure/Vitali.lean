/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Measure.Euclidean
import Mathlib.SetTheory.Cardinal.Free

/-! # A Vitali set and the overlap of its translates

Choose one point of the unit ball from each coset of a countable dense
subgroup. Countably many disjoint translates of the resulting set `V`
stay inside a ball, and other translates of `V` cover the whole space.
A countably additive measure of all *sets* could not be invariant.

As sublocales, the disjoint translates are not disjoint. Some translate
of `V` meets `V` in a sublocale of positive measure, and that sublocale
has no points. See `exists_vitali`.
-/

open scoped ENNReal Pointwise
open TopologicalSpace MeasureTheory SigmaSublocale SigmaValuation
noncomputable section

namespace Euclidean

/-- A separable group has a countable dense subgroup. -/
theorem exists_countable_dense_addSubgroup (E : Type*) [NormedAddCommGroup E]
    [SeparableSpace E] : ∃ Q : AddSubgroup E, Countable Q ∧ Dense (Q : Set E) := by
  obtain ⟨D, count, dense⟩ := exists_countable_dense E
  have := count.to_subtype
  let f := FreeAbelianGroup.lift ((↑) : D → E)
  exact ⟨f.range, (Set.countable_range f).to_subtype, dense.mono fun d hd =>
    ⟨FreeAbelianGroup.of ⟨d, hd⟩, FreeAbelianGroup.lift_apply_of _ _⟩⟩

/-- One representative in the unit ball for each coset of a dense subgroup. -/
theorem exists_transversal {E : Type*} [NormedAddCommGroup E] (Q : AddSubgroup E)
    (dense : Dense (Q : Set E)) :
    ∃ V ⊆ Metric.ball (0 : E) 1, (∀ x, ∃ q ∈ Q, x ∈ q +ᵥ V) ∧
      ∀ p ∈ Q, ∀ q ∈ Q, p ≠ q → Disjoint (p +ᵥ V) (q +ᵥ V) := by
  have rep (c : E ⧸ Q) : ∃ v ∈ Metric.ball (0 : E) 1, (v : E ⧸ Q) = c := by
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective c
    obtain ⟨q, hq, near⟩ := Metric.dense_iff.mp dense x 1 one_pos
    refine ⟨x - q, ?_, QuotientAddGroup.eq.mpr ?_⟩
    · rw [mem_ball_zero_iff, ← dist_eq_norm, dist_comm]
      exact hq
    · simpa using near
  choose v ball mk using rep
  refine ⟨Set.range v, Set.range_subset_iff.mpr ball, fun x => ?_, fun p hp q hq ne => ?_⟩
  · refine ⟨x - v x, ?_, v x, ⟨_, rfl⟩, sub_add_cancel _ _⟩
    have h := QuotientAddGroup.eq.mp (mk (x : E ⧸ Q))
    rwa [neg_add_eq_sub] at h
  · rw [Set.disjoint_left]
    rintro _ ⟨_, ⟨c, rfl⟩, rfl⟩ ⟨_, ⟨d, rfl⟩, e⟩
    change q + v d = p + v c at e
    have cd : c = d := by
      have diff : -v c + v d = p - q := by
        rw [neg_add_eq_sub, sub_eq_sub_iff_add_eq_add, add_comm, e, add_comm]
      rw [← mk c, ← mk d, QuotientAddGroup.eq, diff]
      exact Q.sub_mem hp hq
    subst cd
    exact ne (add_right_cancel e).symm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Intersections of sublocales move with their terms. -/
theorem move_inf (e : E ≃ᵢ E) (Y Z : SigmaSublocale (Opens E)) :
    move e (Y ⊓ Z) = move e Y ⊓ move e Z := by
  simpa [Set.image_pair] using! pullback_sInf (comapHom (e.toHomeomorph : C(E, E))) {Y, Z}

/-- A measurable set of finite measure has null overlap with every set
disjoint from it. Positive overlap therefore detects nonmeasurability. -/
theorem overlap_null {S T : Set E} (meas : NullMeasurableSet S volume)
    (fin : volume S ≠ ⊤) (fin' : volume T ≠ ⊤) (h : Disjoint S T) :
    volumeSub E (ofSet S ⊓ ofSet T) = 0 := by
  have add := volume_add_volume S T
  rw [measure_union₀' meas h.aedisjoint] at add
  exact (ENNReal.add_right_inj (ENNReal.add_ne_top.mpr ⟨fin, fin'⟩)).mp
    (add.symm.trans (add_zero _).symm)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- A dense set has infinitely many points in the unit ball. -/
theorem infinite_inter_ball [Nontrivial E] {Q : Set E} (dense : Dense Q) :
    (Metric.ball (0 : E) 1 ∩ Q).Infinite := by
  intro fin
  have sub := dense.open_subset_closure_inter (Metric.isOpen_ball (x := (0 : E)) (ε := 1))
  rw [fin.isClosed.closure_eq] at sub
  have : (nhdsWithin (0 : E) {0}ᶜ).NeBot := Module.punctured_nhds_neBot ℝ E 0
  exact infinite_of_mem_nhds (0 : E) (Metric.ball_mem_nhds 0 one_pos) (fin.subset sub)

variable (E) in
/-- **Vitali's construction, as sublocales.** Some bounded set `V` has a
disjoint translate `r + V` such that the two overlap, as sublocales, in
positive measure. The overlap has no points. It is the exact defect of
additivity, and in particular `V` is not measurable. -/
theorem exists_vitali [Nontrivial E] :
    ∃ V ⊆ Metric.ball (0 : E) 1, ∃ r : E, Disjoint V (r +ᵥ V) ∧
      0 < volumeSub E (ofSet V ⊓ ofSet (r +ᵥ V)) ∧
      (∀ x, ¬ CantorSpace.PointLivesIn x (ofSet V ⊓ ofSet (r +ᵥ V))) ∧
      volume (V ∪ (r +ᵥ V)) < volume V + volume (r +ᵥ V) ∧
      ¬ NullMeasurableSet V volume := by
  obtain ⟨Q, cQ, dQ⟩ := exists_countable_dense_addSubgroup E
  obtain ⟨V, ball, cover, disj⟩ := exists_transversal Q dQ
  -- Infinitely many of its elements are in the unit ball.
  have inf : (Metric.ball (0 : E) 1 ∩ Q).Infinite := infinite_inter_ball dQ
  let s := inf.natEmbedding
  obtain ⟨t, onto⟩ := exists_surjective_nat Q
  have sQ (i) : (s i : E) ∈ Q := (s i).property.2
  -- Move the `i`th translate of `V` to the `i`th coset.
  obtain ⟨i, j, ne, pos⟩ := exists_positive_overlap (fun i => (s i : E) +ᵥ V)
    (fun i => IsometryEquiv.addLeft ((t i : E) - s i)) (by
      have bounded : volume (⋃ i, (s i : E) +ᵥ V) < ⊤ := by
        refine (measure_mono ?_).trans_lt (measure_ball_lt_top (x := (0 : E)) (r := 2))
        rw [Set.iUnion_subset_iff]
        rintro i _ ⟨v, hv, rfl⟩
        have a := mem_ball_zero_iff.mp (s i).property.1
        have b := mem_ball_zero_iff.mp (ball hv)
        rw [mem_ball_zero_iff]
        change ‖(s i : E) + v‖ < 2
        linarith [norm_add_le (s i : E) v]
      have all : (⋃ i, IsometryEquiv.addLeft ((t i : E) - s i) '' ((s i : E) +ᵥ V)) =
          Set.univ := by
        rw [Set.eq_univ_iff_forall]
        intro x
        obtain ⟨q, hq, v, hv, rfl⟩ := cover x
        obtain ⟨i, hi⟩ := onto ⟨q, hq⟩
        refine Set.mem_iUnion.mpr ⟨i, _, ⟨v, hv, rfl⟩, ?_⟩
        change (t i : E) - s i + (s i + v) = q + v
        rw [hi, ← add_assoc, sub_add_cancel]
      rw [all, measure_univ_of_isAddLeftInvariant]
      exact bounded)
  let r : E := (s j : E) - s i
  have nz : (0 : E) ≠ r := fun e =>
    ne (s.injective (Subtype.ext (sub_eq_zero.mp e.symm).symm))
  have dj : Disjoint V (r +ᵥ V) := by
    simpa only [zero_vadd] using disj 0 Q.zero_mem r (Q.sub_mem (sQ j) (sQ i)) nz
  -- Translate the overlap back to `V`.
  have back : 0 < volumeSub E (ofSet V ⊓ ofSet (r +ᵥ V)) := by
    let e := IsometryEquiv.addLeft (s i : E)
    have hi : e ⁻¹' ((s i : E) +ᵥ V) = V := e.injective.preimage_image V
    have hj : e ⁻¹' ((s j : E) +ᵥ V) = r +ᵥ V := by
      have k : (s j : E) +ᵥ V = e '' (r +ᵥ V) := by
        change _ = (s i : E) +ᵥ (r +ᵥ V)
        rw [vadd_vadd, add_sub_cancel]
      rw [k, e.injective.preimage_image]
    rwa [← volumeSub_isometry e, move_inf, move_ofSet, move_ofSet, hi, hj] at pos
  have fin : volume V ≠ ⊤ := ((measure_mono ball).trans_lt measure_ball_lt_top).ne
  have fin' : volume (r +ᵥ V) ≠ ⊤ := by rwa [measure_vadd]
  refine ⟨V, ball, r, dj, back, overlap_no_points dj, ?_, fun meas =>
    back.ne' (overlap_null meas fin fin' dj)⟩
  rw [volume_add_volume]
  exact ENNReal.lt_add_right (ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨fin, fin'⟩)
    (measure_union_le _ _)) back.ne'

end Euclidean
end
