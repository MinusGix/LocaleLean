/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Measure.AlmostEverywhere
import LocaleLean.Measure.Vitali

/-! # Infinitely many disjoint sets, each everywhere of full measure

Euclidean space is the disjoint union of infinitely many translates of a
single set, each of which has full outer measure in every measurable set.

As sublocales these pieces overlap as much as possible. The intersection
of *all* of them has full measure in every open set, and no points. See
`exists_full_partition`.

The pieces are invariant under a countable dense group of translations.
A set of positive outer measure with this invariance meets every set of
positive measure (`null_of_disjoint_invariant`), by Steinhaus's theorem.
-/

open scoped ENNReal Pointwise
open TopologicalSpace MeasureTheory SigmaSublocale SigmaValuation
noncomputable section

namespace Euclidean
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Some translate of `A` meets `B` in positive measure. -/
theorem exists_translate_inter {A B : Set E} (mA : MeasurableSet A) (mB : MeasurableSet B)
    (hA : volume A ≠ 0) (hB : volume B ≠ 0) :
    ∃ x : E, volume (A ∩ (x + ·) ⁻¹' B) ≠ 0 := by
  by_contra! null
  let P : Set (E × E) := {p | p.2 ∈ A ∧ p.1 + p.2 ∈ B}
  have mP : MeasurableSet P := (measurable_snd mA).inter (measurable_add mB)
  have zero : (volume.prod volume) P = 0 := by
    rw [Measure.prod_apply mP]
    exact (lintegral_congr null).trans lintegral_zero
  rw [Measure.prod_apply_symm mP, lintegral_eq_zero_iff (measurable_measure_prodMk_right mP)]
    at zero
  refine hA (measure_mono_null (fun y hy => ?_) zero)
  change ¬ volume {x | y ∈ A ∧ x + y ∈ B} = 0
  have e : {x | y ∈ A ∧ x + y ∈ B} = (· + y) ⁻¹' B := by
    ext x
    exact and_iff_right hy
  rwa [e, measure_preimage_add_right]

/-- A dense set of translations moves some point of `A` into `B`. -/
theorem exists_dense_translate {Q A B : Set E} (dense : Dense Q)
    (mA : MeasurableSet A) (mB : MeasurableSet B) (hA : volume A ≠ 0) (hB : volume B ≠ 0) :
    ∃ q ∈ Q, ∃ a ∈ A, q + a ∈ B := by
  obtain ⟨x, hx⟩ := exists_translate_inter mA mB hA hB
  have near := Measure.sub_mem_nhds_zero_of_addHaar_pos volume _
    (mA.inter (measurable_const_add x mB)) (pos_iff_ne_zero.mpr hx)
  have near' : (· - x) ⁻¹' ((A ∩ (x + ·) ⁻¹' B) - (A ∩ (x + ·) ⁻¹' B)) ∈ nhds x :=
    (continuous_sub_right x).continuousAt.preimage_mem_nhds (by rwa [sub_self])
  obtain ⟨q, hq, a, ha, b, hb, e⟩ := dense.inter_nhds_nonempty near'
  refine ⟨q, hq, b, hb.1, ?_⟩
  have k : q + b = x + a := by
    change a - b = q - x at e
    rw [eq_add_of_sub_eq e]
    abel
  rw [k]
  exact ha.2

/-- **A zero-one law.** If `W` is not null and is invariant under a
countable dense group of translations, every measurable set disjoint from
it is null. No measurability of `W` is assumed. -/
theorem null_of_disjoint_invariant (Q : AddSubgroup E) [Countable Q] (dense : Dense (Q : Set E))
    {W : Set E} (inv : ∀ q ∈ Q, ∀ x ∈ W, q + x ∈ W) (pos : volume W ≠ 0)
    {C : Set E} (mC : MeasurableSet C) (disj : Disjoint C W) : volume C = 0 := by
  by_contra hC
  let D : Set E := ⋃ q : Q, (q : E) +ᵥ C
  have mD : MeasurableSet D := .iUnion fun q => mC.const_vadd (q : E)
  have sub : W ⊆ Dᶜ := by
    intro x hx hD
    obtain ⟨q, c, hc, rfl⟩ := Set.mem_iUnion.mp hD
    have k := inv _ (Q.neg_mem q.2) _ hx
    change -(q : E) + (q + c) ∈ W at k
    rw [neg_add_cancel_left] at k
    exact disj.le_bot ⟨hc, k⟩
  obtain ⟨q, hq, c, hc, out⟩ := exists_dense_translate dense mC mD.compl hC
    (fun h => pos (measure_mono_null sub h))
  exact out (Set.mem_iUnion.mpr ⟨⟨q, hq⟩, c, hc, rfl⟩)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- An uncountable abelian group splits into infinitely many translates of
one set, each invariant under a given countable subgroup. -/
theorem exists_invariant_partition [Uncountable E] (Q : AddSubgroup E) [Countable Q] :
    ∃ (W : ℕ → Set E) (r : ℕ → E), (∀ n, W n = r n +ᵥ W 0) ∧
      Pairwise (Function.onFun Disjoint W) ∧ (⋃ n, W n) = Set.univ ∧
      ∀ n, ∀ q ∈ Q, ∀ x ∈ W n, q + x ∈ W n := by
  have : Infinite (E ⧸ Q) := by
    by_contra fin
    rw [not_infinite_iff_finite] at fin
    exact not_countable (α := E) (AddSubgroup.addGroupEquivQuotientProdAddSubgroup
      (s := Q)).injective.countable
  -- A countably infinite subgroup of the quotient, and a representative of each coset.
  let f := FreeAbelianGroup.lift (Infinite.natEmbedding (E ⧸ Q))
  let R := f.range
  have cR : Countable R := (Set.countable_range f).to_subtype
  have iR : Infinite R := Infinite.of_injective
    (fun n => (⟨_, FreeAbelianGroup.of n, FreeAbelianGroup.lift_apply_of _ _⟩ : R))
    fun m n e => (Infinite.natEmbedding (E ⧸ Q)).injective (congrArg Subtype.val e)
  obtain ⟨num⟩ := nonempty_denumerable R
  let e : R ≃ ℕ := num.eqv
  let rep (g : E ⧸ Q) : E ⧸ Q := Quotient.out (g : (E ⧸ Q) ⧸ R)
  have mem (g) : g - rep g ∈ R := by
    have h : ((rep g : E ⧸ Q) : (E ⧸ Q) ⧸ R) = g := Quotient.out_eq _
    have k := QuotientAddGroup.eq.mp h
    rwa [neg_add_eq_sub] at k
  have rep_add (g) (s : R) : rep (s + g) = rep g := by
    have h : (((s : E ⧸ Q) + g : E ⧸ Q) : (E ⧸ Q) ⧸ R) = g := by
      rw [QuotientAddGroup.eq]
      simp [s.2]
    exact congrArg Quotient.out h
  -- The pieces are the fibres of the displacement from the representative.
  let c (x : E) : R := ⟨(x : E ⧸ Q) - rep x, mem _⟩
  have shift (s : R) (y x : E) (hy : (y : E ⧸ Q) = s) : c (y + x) = s + c x := by
    apply Subtype.ext
    change ((y + x : E) : E ⧸ Q) - rep ((y + x : E) : E ⧸ Q) = s + ((x : E ⧸ Q) - rep x)
    rw [QuotientAddGroup.mk_add, hy, rep_add, add_sub_assoc]
  choose lift hlift using fun s : R => QuotientAddGroup.mk_surjective (s : E ⧸ Q)
  refine ⟨fun n => {x | c x = e.symm n}, fun n => lift (e.symm n - e.symm 0), fun n => ?_,
    fun m n ne => ?_, ?_, fun n q hq x hx => ?_⟩
  · ext x
    rw [Set.mem_vadd_set_iff_neg_vadd_mem]
    change c x = _ ↔ c (-lift _ + x) = _
    rw [shift (-(e.symm n - e.symm 0)) _ _ (by rw [QuotientAddGroup.mk_neg, hlift]; rfl),
      neg_add_eq_iff_eq_add, sub_add_cancel]
  · rw [Function.onFun, Set.disjoint_left]
    exact fun x hm hn => ne (e.symm.injective (hm.symm.trans hn))
  · exact Set.eq_univ_iff_forall.mpr fun x =>
      Set.mem_iUnion.mpr ⟨e (c x), (e.symm_apply_apply _).symm⟩
  · change c (q + x) = _
    rw [shift 0 q x ((QuotientAddGroup.eq_zero_iff q).mpr hq), zero_add]
    exact hx

variable (E) in
/-- **Vitali's construction at full strength.** Euclidean space is the
disjoint union of infinitely many translates `W n` of one set. Each has
full outer measure in every measurable set. The sublocales they span all
contain one sublocale of full measure: the intersection of all of them
keeps the whole measure of every open set, and has no points. -/
theorem exists_full_partition [Nontrivial E] :
    ∃ (W : ℕ → Set E) (r : ℕ → E), (∀ n, W n = r n +ᵥ W 0) ∧
      Pairwise (Function.onFun Disjoint W) ∧ (⋃ n, W n) = Set.univ ∧
      (∀ n S, MeasurableSet S → volume (S ∩ W n) = volume S) ∧
      (∀ U : Opens E, volumeSub E ((⨅ n, ofSet (W n)) ⊓ openSub U) = volume (U : Set E)) ∧
      ∀ x, ¬ CantorSpace.PointLivesIn x (⨅ n, ofSet (W n)) := by
  obtain ⟨Q, cQ, dQ⟩ := exists_countable_dense_addSubgroup E
  have : Uncountable E := Cardinal.aleph0_lt_mk_iff.mp
    (Cardinal.aleph0_lt_continuum.trans_le (continuum_le_cardinal_of_module ℝ E))
  obtain ⟨W, r, translate, disj, cover, inv⟩ := exists_invariant_partition Q
  have pos (n) : volume (W n) ≠ 0 := by
    intro zero
    have all (m) : volume (W m) = 0 := by
      rw [translate n, measure_vadd] at zero
      rw [translate m, measure_vadd, zero]
    have h := measure_iUnion_null all
    rw [cover] at h
    exact NeZero.ne (volume : Measure E) (Measure.measure_univ_eq_zero.mp h)
  have full (n) {C : Set E} (mC : MeasurableSet C) (d : Disjoint C (W n)) : volume C = 0 :=
    null_of_disjoint_invariant Q dQ (inv n) (pos n) mC d
  refine ⟨W, r, translate, disj, cover, fun n S mS => ?_, fun U => ?_, fun x hx => ?_⟩
  · refine le_antisymm (measure_mono Set.inter_subset_left) ?_
    have m := measurableSet_toMeasurable volume (S ∩ W n)
    have null : volume (S \ toMeasurable volume (S ∩ W n)) = 0 :=
      full n (mS.diff m) (Set.disjoint_left.mpr fun x hx hW =>
        hx.2 (subset_toMeasurable _ _ ⟨hx.1, hW⟩))
    rw [← measure_toMeasurable (S ∩ W n)]
    exact measure_mono_ae (ae_subset.mpr null)
  · refine le_antisymm ?_ ?_
    · rw [← volumeSub_openSub]
      exact outerSub_mono _ inf_le_right
    · calc volume (U : Set E) = (volumeOpens E).outerSub (aeSub volume ⊓ openSub U) :=
            (outerSub_aeSub_inf volume U).symm
        _ ≤ _ := outerSub_mono _ (inf_le_inf_right _ (_root_.le_iInf fun n =>
            aeSub_le_ofSet volume fitted fun C hC d => full n hC.measurableSet d))
  · refine overlap_no_points (disj zero_ne_one) x fun U V h => hx U V ?_
    exact (le_inf (_root_.iInf_le _ 0) (_root_.iInf_le _ 1) : (⨅ n, ofSet (W n)) ≤ _) U V h

end Euclidean
end
