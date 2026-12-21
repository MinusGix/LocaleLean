/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Measure.ZeroOne
import LocaleLean.Measure.VitaliPartition

/-! # Translation-invariant parts of Euclidean space

Let `Q` be a countable dense group of translations of `E`. An arbitrary
sublocale of `E` invariant under `Q` is of one of three kinds.

* It is empty.
* It is null and contains the smallest dense sublocale.
* It contains the random part, `aeSub volume`, and so has full measure in
  every open set.

Each of the two bounds is attained (`isLeast_dense`, `isLeast_random`),
and the first lies strictly below the second (`densestSub_lt_aeSub`).

There is also no Vitali decomposition into sublocales. If the
translates of `Z` have null overlaps, `Z` is null (`null_of_null_overlaps`),
and countably many translates cannot cover the space.
-/

open scoped ENNReal Pointwise
open TopologicalSpace MeasureTheory SigmaSublocale SigmaValuation

namespace Euclidean
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (Q : AddSubgroup E)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- A dense group of translations acts minimally. -/
theorem isMinimal_of_dense (dense : Dense (Q : Set E)) : AddAction.IsMinimal Q E := by
  refine ⟨fun x => ?_⟩
  have h := dense.preimage (Homeomorph.subRight x).isOpenMap
  refine h.mono fun y hy => ⟨⟨y - x, hy⟩, ?_⟩
  change y - x + x = y
  rw [sub_add_cancel]

/-- A countable dense group of translations is ergodic for Lebesgue measure. -/
theorem ergodic_of_dense [Countable Q] (dense : Dense (Q : Set E)) :
    ErgodicVAdd Q E (volume : Measure E) := by
  refine ⟨fun {S} mS inv => Filter.eventuallyEmptyOrUniv_iff'.mpr ?_⟩
  let T : Set E := ⋂ q : Q, (q +ᵥ ·) ⁻¹' S
  have mT : MeasurableSet T := .iInter fun q => measurable_const_vadd q mS
  have eT : T =ᵐ[volume] S := by
    have all := ae_all_iff.mpr fun q : Q => (inv q).mem_iff
    filter_upwards [all] with x hx
    exact ⟨fun k => (hx 0).mp (Set.mem_iInter.mp k 0), fun k =>
      Set.mem_iInter.mpr fun g => (hx g).mpr k⟩
  by_cases null : volume T = 0
  · exact .inl (eT.symm.trans (ae_eq_empty.mpr null))
  refine .inr (eT.symm.trans (ae_eq_univ.mpr ?_))
  refine null_of_disjoint_invariant Q dense (fun q hq x hx => ?_) null mT.compl
    disjoint_compl_left
  refine Set.mem_iInter.mpr fun p => ?_
  have k := Set.mem_iInter.mp hx (p + ⟨q, hq⟩)
  change (p : E) + (q + x) ∈ S
  change (p : E) + q + x ∈ S at k
  rwa [← add_assoc]

variable {Q}

/-- **Zero-one law.** A sublocale invariant under a countable dense group
of translations is null or contains the random part. -/
theorem zero_one [Countable Q] (dense : Dense (Q : Set E)) {Z : SigmaSublocale (Opens E)}
    (inv : AddInvariant Q Z) : volumeSub E Z = 0 ∨ aeSub volume ≤ Z :=
  have := ergodic_of_dense Q dense
  outerSub_eq_zero_or_aeSub_le_of_addInvariant volume fitted inv

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [InnerProductSpace ℝ E] in
/-- The least nonempty invariant sublocale is the smallest dense one. -/
theorem isLeast_dense [Countable Q] (dense : Dense (Q : Set E)) :
    IsLeast {Z : SigmaSublocale (Opens E) | AddInvariant Q Z ∧ Z ≠ ⊥} densestSub :=
  have := isMinimal_of_dense Q dense
  isLeast_densestSub_vadd

/-- The least invariant sublocale that is not null is the random part. -/
theorem isLeast_random [Countable Q] (dense : Dense (Q : Set E)) :
    IsLeast {Z : SigmaSublocale (Opens E) | AddInvariant Q Z ∧ volumeSub E Z ≠ 0}
      (aeSub volume) :=
  have := ergodic_of_dense Q dense
  isLeast_aeSub_vadd volume fitted (NeZero.ne _)

variable (E) in
/-- The smallest dense sublocale is null. -/
theorem volumeSub_densestSub [Nontrivial E] : volumeSub E densestSub = 0 := by
  obtain ⟨D, count, dense⟩ := exists_countable_dense E
  refine le_zero_iff.mp ((outerSub_mono _ (le_densestSub (ofSet_isDense dense))).trans ?_)
  exact (volumeSub_ofSet D).trans_le (count.measure_zero volume).le

variable (E) in
/-- The two least invariant sublocales are different. -/
theorem densestSub_lt_aeSub [Nontrivial E] :
    (densestSub : SigmaSublocale (Opens E)) < aeSub volume := by
  obtain ⟨Q, _, dense⟩ := exists_countable_dense_addSubgroup E
  have random := (isLeast_random dense).1
  refine lt_of_le_of_ne ((isLeast_dense dense).2 ⟨random.1, fun e => random.2 ?_⟩)
    fun e => random.2 (e ▸ volumeSub_densestSub E)
  rw [e]
  exact outerSub_bot _

/-- There is no maximal null invariant sublocale. Another orbit can always
be added, and a sublocale containing every orbit is the whole space. -/
theorem not_maximal_null [Nontrivial E] [Countable Q] (Z : SigmaSublocale (Opens E)) :
    ¬ Maximal (fun Z : SigmaSublocale (Opens E) => AddInvariant Q Z ∧ volumeSub E Z = 0) Z := by
  intro max
  have orbit (x : E) : ofSet {x} ≤ Z := by
    let O : Set E := Set.range fun q : Q => (q : E) + x
    have invO : AddInvariant Q (ofSet O) := addInvariant_ofSet fun g => by
      ext y
      refine ⟨fun ⟨k, hk⟩ => ⟨-g + k, ?_⟩, fun ⟨k, hk⟩ => ⟨g + k, ?_⟩⟩
      · change (k : E) + x = (g : E) + y at hk
        change -(g : E) + k + x = y
        rw [add_assoc, hk, neg_add_cancel_left]
      · change (k : E) + x = y at hk
        change (g : E) + k + x = (g : E) + y
        rw [add_assoc, hk]
    have null : volumeSub E (Z ⊔ ofSet O) = 0 := by
      have m := outerSub_modular (volumeOpens E) fitted Z (ofSet O)
      have o : (volumeOpens E).outerSub (ofSet O) = 0 :=
        (volumeSub_ofSet O).trans ((Set.countable_range _).measure_zero volume)
      rw [show (volumeOpens E).outerSub Z = 0 from max.1.2, o, add_zero] at m
      exact (add_eq_zero.mp m.symm).1
    have inv : AddInvariant Q (Z ⊔ ofSet O) := fun g => by
      rw [OrderIso.map_sup, max.1.1 g, invO g]
    have mem : x ∈ O := ⟨0, zero_add x⟩
    exact (ofSet_mono (Set.singleton_subset_iff.mpr mem)).trans
      (le_sup_right.trans (max.2 ⟨inv, null⟩ le_sup_left))
  have top : Z = ⊤ := top_unique (ofSet_univ.symm.trans_le
    (ofSet_le_iff_singleton.mpr fun x _ => orbit x))
  have k := max.1.2
  rw [top, ← ofSet_univ, volumeSub_ofSet] at k
  exact NeZero.ne (volume : Measure E) (Measure.measure_univ_eq_zero.mp k)

/-- Translation of a sublocale by an element of `Q`. -/
theorem volumeSub_translate (q : Q) (Z : SigmaSublocale (Opens E)) :
    volumeSub E (homeoIso (Homeomorph.vadd q) Z) = volumeSub E Z :=
  volumeSub_isometry (IsometryEquiv.addLeft (q : E)) Z

/-- **No Vitali sublocale.** If the translates of `Z` by a dense group
overlap in null sublocales, then `Z` is null. -/
theorem null_of_null_overlaps [Nontrivial E] (dense : Dense (Q : Set E))
    {Z : SigmaSublocale (Opens E)}
    (null : Pairwise fun p q : Q => volumeSub E
      (homeoIso (Homeomorph.vadd p) Z ⊓ homeoIso (Homeomorph.vadd q) Z) = 0) :
    volumeSub E Z = 0 := by
  -- It is enough to treat the part of `Z` in a ball.
  suffices local0 : ∀ R : ℝ, volumeSub E (Z ⊓ openSub ⟨Metric.ball 0 R, Metric.isOpen_ball⟩) = 0 by
    let B (n : ℕ) : Opens E := ⟨Metric.ball 0 n, Metric.isOpen_ball⟩
    have mono : Monotone B := fun m n h => Metric.ball_subset_ball (Nat.cast_le.mpr h)
    have cover : SigmaCompleteLattice.σSup B = ⊤ := by
      apply Opens.ext
      ext x
      refine iff_of_true (mem_σSup.mpr ?_) trivial
      obtain ⟨n, hn⟩ := exists_nat_gt ‖x‖
      exact ⟨n, mem_ball_zero_iff.mpr hn⟩
    have e : Z = SigmaCompleteLattice.σSup fun n => Z ⊓ openSub (B n) := by
      refine Eq.trans ?_ ((inf_openSub_σSup Z B).trans (iSup_eq_sSup _))
      rw [cover, ← ofSet_open, Opens.coe_top, ofSet_univ, inf_top_eq]
    rw [e]
    refine (outerSub_σcontinuous _ fun m n l =>
      inf_le_inf_left _ (openSub_mono (mono l))).trans ?_
    simp only [ENNReal.iSup_eq_zero]
    exact fun n => local0 n
  intro R
  let B : Opens E := ⟨Metric.ball 0 R, Metric.isOpen_ball⟩
  let C : Opens E := ⟨Metric.ball 0 (R + 1), Metric.isOpen_ball⟩
  change volumeSub E (Z ⊓ openSub B) = 0
  -- Infinitely many translates of that part lie in a larger ball.
  have inf : (Metric.ball (0 : E) 1 ∩ Q).Infinite := infinite_inter_ball dense
  let s (i : ℕ) : Q := ⟨inf.natEmbedding _ i, (inf.natEmbedding _ i).2.2⟩
  have inj : Function.Injective s := fun i j h =>
    (inf.natEmbedding _).injective (Subtype.ext (congrArg (Subtype.val : Q → E) h))
  let T (i : ℕ) := homeoIso (Homeomorph.vadd (-s i)) (Z ⊓ openSub B)
  have inside (i) : T i ≤ openSub C := by
    refine ((homeoIso _).monotone inf_le_right).trans ?_
    rw [homeoIso_openSub]
    refine openSub_mono fun x hx => ?_
    change -((s i : Q) : E) + x ∈ Metric.ball 0 R at hx
    have a := mem_ball_zero_iff.mp hx
    have b := mem_ball_zero_iff.mp (inf.natEmbedding _ i).2.1
    change ‖((s i : Q) : E)‖ < 1 at b
    refine mem_ball_zero_iff.mpr ?_
    have c := norm_add_le ((s i : Q) : E) (-((s i : Q) : E) + x)
    rw [add_neg_cancel_left] at c
    linarith
  have apart : Pairwise fun i j => (volumeOpens E).outerSub (T i ⊓ T j) = 0 := fun i j h =>
    le_zero_iff.mp ((outerSub_mono _ (inf_le_inf ((homeoIso _).monotone inf_le_left)
      ((homeoIso _).monotone inf_le_left))).trans (null fun e => h (inj (neg_injective e))).le)
  by_contra pos
  obtain ⟨n, hn⟩ := ENNReal.exists_nat_mul_gt pos
    (measure_ball_lt_top (μ := (volume : Measure E)) (x := 0) (r := R + 1)).ne
  refine hn.not_ge ?_
  calc (n : ℝ≥0∞) * volumeSub E (Z ⊓ openSub B)
      = ∑ i ∈ Finset.range n, (volumeOpens E).outerSub (T i) := by
        have same (i) : (volumeOpens E).outerSub (T i) = volumeSub E (Z ⊓ openSub B) :=
          volumeSub_translate (-s i) _
        simp only [same, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ = (volumeOpens E).outerSub ((Finset.range n).sup T) :=
        (outerSub_finset_sup (volumeOpens E) fitted T apart _).symm
    _ ≤ (volumeOpens E).outerSub (openSub C) :=
        outerSub_mono _ (Finset.sup_le fun i _ => inside i)
    _ = _ := outerSub_openSub _ C

/-- The translates of a sublocale that is not null cover the random part. -/
theorem random_le_translates [Countable Q] (dense : Dense (Q : Set E))
    {Z : SigmaSublocale (Opens E)} (pos : volumeSub E Z ≠ 0) :
    aeSub volume ≤ ⨆ q : Q, homeoIso (Homeomorph.vadd q) Z :=
  have := ergodic_of_dense Q dense
  aeSub_le_iSup_vadd volume fitted pos

end Euclidean
