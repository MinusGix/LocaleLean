/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Measure.AlmostEverywhere
import LocaleLean.SigmaSublocale.Invariant
import Mathlib.Dynamics.Ergodic.Action.Basic

/-! # A zero-one law for sublocales

Ergodicity speaks of invariant measurable sets. On a fitted space it
controls all invariant sublocales, with no measurability condition:
each one is null or contains the random part `aeSub μ`.

* `ergodic_iff`: for one measure-preserving map of a finite measure,
  this property is equivalent to ergodicity.
* `ergodicSMul_iff`: the same for a countable group acting on a locally
  finite measure, possibly infinite.
* `isLeast_aeSub`: for such an action `aeSub μ` is the least invariant
  sublocale that is not null. The measure enters only through its null
  sublocales.

The proof needs a null `Gδ` criterion, `outerSub_eq_zero_of_iInter`: a
sublocale below countably many opens is null if the intersection of the
opens, taken as sets, is null.
-/

open scoped ENNReal
open TopologicalSpace MeasureTheory SigmaSublocale SigmaCompleteLattice

namespace SigmaValuation
variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  (μ : Measure X)

/-- Restricting a set of points to an open set. -/
theorem ofSet_inf_openSub {X : Type*} [TopologicalSpace X] (S : Set X) (V : Opens X) :
    ofSet S ⊓ openSub V = ofSet (S ∩ V) := by
  ext A B
  rw [openSub_inf_rel']
  constructor
  · intro h x hx
    exact ⟨fun a => ((h x hx.1).mp ⟨a, hx.2⟩).1, fun b => ((h x hx.1).mpr ⟨b, hx.2⟩).1⟩
  · exact fun h x hx => ⟨fun a => ⟨(h x ⟨hx, a.2⟩).mp a.1, a.2⟩,
      fun b => ⟨(h x ⟨hx, b.2⟩).mpr b.1, b.2⟩⟩

section Local
variable [SecondCountableTopology X] [IsLocallyFiniteMeasure μ]

omit [BorelSpace X] in
/-- An increasing sequence of opens of finite measure that covers the space. -/
theorem exists_open_exhaustion : ∃ V : ℕ → Opens X, Monotone V ∧ (∀ n, μ (V n) ≠ ⊤) ∧
    σSup V = ⊤ := by
  let F := μ.finiteSpanningSetsInOpen'
  let W (n : ℕ) : Opens X := ⟨F.set n, F.set_mem n⟩
  refine ⟨fun n => (Finset.range (n + 1)).sup W, fun m n h => Finset.sup_mono
    (Finset.range_mono (Nat.succ_le_succ h)), fun n => ?_, ?_⟩
  · have fin : ∀ s : Finset ℕ, μ (s.sup W : Opens X) ≠ ⊤ := by
      intro s
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih =>
        rw [Finset.sup_cons]
        exact ((measure_union_le _ _).trans_lt
          (ENNReal.add_lt_top.mpr ⟨F.finite a, ih.lt_top⟩)).ne
    exact fin _
  · apply Opens.ext
    ext x
    refine iff_of_true (mem_σSup.mpr ?_) trivial
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp (F.spanning ▸ Set.mem_univ x)
    exact ⟨n, (Finset.le_sup (f := W) (Finset.self_mem_range_succ n) : W n ≤ _) hn⟩

/-- A sublocale is null if it is null in every open set of finite measure. -/
theorem outerSub_eq_zero_of_local {Z : SigmaSublocale (Opens X)}
    (h : ∀ V : Opens X, μ V ≠ ⊤ → (ofMeasure μ).outerSub (Z ⊓ openSub V) = 0) :
    (ofMeasure μ).outerSub Z = 0 := by
  obtain ⟨V, mono, fin, cover⟩ := exists_open_exhaustion μ
  have e : Z = σSup fun n => Z ⊓ openSub (V n) := by
    refine Eq.trans ?_ ((inf_openSub_σSup Z V).trans (iSup_eq_sSup _))
    rw [cover, ← ofSet_open, Opens.coe_top, ofSet_univ, inf_top_eq]
  rw [e, outerSub_σcontinuous _ fun m n l => inf_le_inf_left _ (openSub_mono (mono l))]
  simp [h _ (fin _)]

/-- **Null `Gδ` criterion.** Countably many open neighbourhoods whose
intersection is a null set force a sublocale to be null. -/
theorem outerSub_eq_zero_of_iInter {ι : Type*} [Countable ι] {Z : SigmaSublocale (Opens X)}
    (U : ι → Opens X) (le : ∀ i, Z ≤ openSub (U i)) (null : μ (⋂ i, (U i : Set X)) = 0) :
    (ofMeasure μ).outerSub Z = 0 := by
  refine outerSub_eq_zero_of_local μ fun V fin => ?_
  cases isEmpty_or_nonempty ι with
  | inl _ =>
    rw [Set.iInter_of_empty] at null
    exact le_zero_iff.mp ((outerSub_le_of_le (ofMeasure μ) inf_le_right).trans
      ((measure_mono (Set.subset_univ _)).trans null.le))
  | inr _ =>
    obtain ⟨s, onto⟩ := exists_surjective_nat ι
    obtain ⟨A, zero, succ⟩ : ∃ A : ℕ → Opens X, A 0 = V ∧ ∀ n, A (n + 1) = A n ⊓ U (s n) :=
      ⟨fun n => Nat.rec V (fun n B => B ⊓ U (s n)) n, rfl, fun _ => rfl⟩
    have anti : Antitone A := antitone_nat_of_succ_le fun n => (succ n).trans_le inf_le_left
    have below (n) : Z ⊓ openSub V ≤ openSub (A n) := by
      induction n with
      | zero => exact inf_le_right.trans_eq (congrArg openSub zero.symm)
      | succ n ih =>
        rw [succ, openSub_inf]
        exact le_inf ih (inf_le_left.trans (le _))
    have lim : μ (⋂ n, (A n : Set X)) = 0 := by
      refine measure_mono_null (fun x hx => Set.mem_iInter.mpr fun i => ?_) null
      obtain ⟨n, rfl⟩ := onto i
      have k : x ∈ A (n + 1) := Set.mem_iInter.mp hx (n + 1)
      rw [succ] at k
      exact k.2
    have cont := Antitone.measure_iInter (μ := μ) (s := fun n => (A n : Set X))
      (fun m n h => anti h) (fun n => (A n).isOpen.measurableSet.nullMeasurableSet)
      ⟨0, by rwa [zero]⟩
    rw [lim] at cont
    exact le_zero_iff.mp ((le_iInf fun n => outerSub_le_of_le _ (below n)).trans cont.symm.le)

/-- A measurable set spans a sublocale containing `aeSub μ` exactly when
its complement is null. -/
theorem aeSub_le_ofSet_iff [μ.OuterRegular] (fit : IsFitted (Opens X)) {S : Set X}
    (mS : MeasurableSet S) : aeSub μ ≤ ofSet S ↔ μ Sᶜ = 0 := by
  refine ⟨fun h => ?_, fun h => aeSub_le_ofSet μ fit fun C _ d =>
    measure_mono_null (fun _ hx => Set.disjoint_left.mp d hx) h⟩
  obtain ⟨V, -, fin, cover⟩ := exists_open_exhaustion μ
  have null (n) : μ (V n \ S) = 0 := by
    have k := outerSub_mono (ofMeasure μ) (inf_le_inf_right (openSub (V n)) h)
    rw [outerSub_aeSub_inf, ofSet_inf_openSub, outerSub_ofSet, Set.inter_comm] at k
    have e := measure_inter_add_sdiff (μ := μ) (V n : Set X) mS
    have t : μ (V n ∩ S) ≠ ⊤ := ne_top_of_le_ne_top (fin n) (measure_mono Set.inter_subset_left)
    refine le_zero_iff.mp ((ENNReal.add_le_add_iff_left t).mp ?_)
    rw [e, add_zero]
    exact k
  refine measure_mono_null (fun x hx => ?_) (measure_iUnion_null null)
  obtain ⟨n, hn⟩ := mem_σSup.mp (show x ∈ σSup V by rw [cover]; trivial)
  exact Set.mem_iUnion.mpr ⟨n, hn, hx⟩

end Local

/-! ### One map -/

/-- **Zero-one law for one map.** Let `f` preserve a finite measure and be
ergodic. A sublocale that `f` maps into itself is null or contains
`aeSub μ`. -/
theorem outerSub_eq_zero_or_aeSub_le [SecondCountableTopology X] [IsFiniteMeasure μ]
    (fit : IsFitted (Opens X)) {f : C(X, X)} (erg : Ergodic f μ)
    {Z : SigmaSublocale (Opens X)} (inv : Z ≤ pullback (comapHom f) Z) :
    (ofMeasure μ).outerSub Z = 0 ∨ aeSub μ ≤ Z := by
  rw [or_iff_not_imp_left]
  refine fun pos => fit _ _ fun U hU => (aeSub_le_openSub μ).mpr ?_
  obtain ⟨W, zero, succ⟩ : ∃ W : ℕ → Opens X, W 0 = U ∧ ∀ n, W (n + 1) = comapHom f (W n) :=
    ⟨fun n => Nat.rec U (fun _ B => comapHom f B) n, rfl, fun _ => rfl⟩
  have le (n) : Z ≤ openSub (W n) := by
    induction n with
    | zero => rwa [zero]
    | succ n ih =>
      rw [succ]
      exact inv.trans ((pullback_mono _ ih).trans_eq (pullback_openSub _ _))
  have shift : (⋂ n, (W n : Set X)) ⊆ f ⁻¹' ⋂ n, (W n : Set X) := fun x hx => by
    refine Set.mem_iInter.mpr fun n => ?_
    have k : x ∈ W (n + 1) := Set.mem_iInter.mp hx (n + 1)
    rwa [succ] at k
  have m : MeasurableSet (⋂ n, (W n : Set X)) := .iInter fun n => (W n).isOpen.measurableSet
  rcases erg.ae_empty_or_univ_of_ae_le_preimage m.nullMeasurableSet
    (.of_forall shift) with h | h
  · exact (pos (outerSub_eq_zero_of_iInter μ W le (ae_eq_empty.mp h))).elim
  · filter_upwards [Filter.eventuallyEqSet_univ.mp h] with x hx using zero ▸ Set.mem_iInter.mp hx 0

/-- **Ergodicity is the zero-one law for sublocales.** -/
theorem ergodic_iff [SecondCountableTopology X] [IsFiniteMeasure μ] [μ.OuterRegular]
    (fit : IsFitted (Opens X)) {f : C(X, X)} (pres : MeasurePreserving f μ μ) :
    Ergodic f μ ↔ ∀ Z : SigmaSublocale (Opens X), Z ≤ pullback (comapHom f) Z →
      (ofMeasure μ).outerSub Z = 0 ∨ aeSub μ ≤ Z := by
  refine ⟨fun erg Z inv => outerSub_eq_zero_or_aeSub_le μ fit erg inv, fun h =>
    .of_preimage_eq pres fun S mS inv => ?_⟩
  rw [Filter.eventuallyEmptyOrUniv_iff']
  have k := h (ofSet S) (le_pullback_of_forall _ _ _ fun U V r x hx =>
    r (f x) (by change x ∈ f ⁻¹' S; rwa [inv]))
  rw [outerSub_ofSet, aeSub_le_ofSet_iff μ fit mS] at k
  exact k.imp ae_eq_empty.mpr fun h => ae_eq_univ.mpr h

/-! ### Countable groups -/

section Action
variable {G : Type*} [Group G] [MulAction G X] [ContinuousConstSMul G X]

/-- Measure-preserving homeomorphisms fix the random part. -/
@[to_additive addInvariant_aeSub]
theorem invariant_aeSub [SMulInvariantMeasure G X μ] : Invariant G (aeSub μ) :=
  invariant_of_le fun g => le_pullback_of_forall _ _ _ fun _ _ h =>
    (measurePreserving_smul g μ).quasiMeasurePreserving.ae h

variable [SecondCountableTopology X] [IsLocallyFiniteMeasure μ] [Countable G]

/-- **Zero-one law for a group.** Under a countable ergodic group an
invariant sublocale is null or contains `aeSub μ`. The measure may be
infinite. -/
@[to_additive outerSub_eq_zero_or_aeSub_le_of_addInvariant]
theorem outerSub_eq_zero_or_aeSub_le_of_invariant [ErgodicSMul G X μ]
    (fit : IsFitted (Opens X)) {Z : SigmaSublocale (Opens X)} (inv : Invariant G Z) :
    (ofMeasure μ).outerSub Z = 0 ∨ aeSub μ ≤ Z := by
  rw [or_iff_not_imp_left]
  refine fun pos => fit _ _ fun U hU => (aeSub_le_openSub μ).mpr ?_
  let W (g : G) : Opens X := comapHom ((Homeomorph.smul g : X ≃ₜ X) : C(X, X)) U
  have le (g) : Z ≤ openSub (W g) := by
    rw [← inv g, ← homeoIso_openSub]
    exact (homeoIso _).monotone hU
  have m : MeasurableSet (⋂ g, (W g : Set X)) := .iInter fun g => (W g).isOpen.measurableSet
  have fixed (h : G) : (h • ·) ⁻¹' (⋂ g, (W g : Set X)) = ⋂ g, (W g : Set X) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_iInter]
    change (∀ g : G, g • h • x ∈ U) ↔ ∀ g : G, g • x ∈ U
    refine ⟨fun k g => ?_, fun k g => ?_⟩
    · have l := k (g * h⁻¹)
      rwa [← mul_smul, inv_mul_cancel_right] at l
    · rw [← mul_smul]
      exact k _
  rcases Filter.eventuallyEmptyOrUniv_iff'.mp (aeconst_of_forall_preimage_smul_ae_eq (μ := μ) G
    m.nullMeasurableSet fun h => .of_eq (fixed h)) with h | h
  · exact (pos (outerSub_eq_zero_of_iInter μ W le (ae_eq_empty.mp h))).elim
  · filter_upwards [Filter.eventuallyEqSet_univ.mp h] with x hx
    have k := Set.mem_iInter.mp hx 1
    change (1 : G) • x ∈ U at k
    rwa [one_smul] at k

/-- For a countable group preserving the measure, ergodicity is the
zero-one law for invariant sublocales. -/
@[to_additive]
theorem ergodicSMul_iff [μ.OuterRegular] [SMulInvariantMeasure G X μ] (fit : IsFitted (Opens X)) :
    ErgodicSMul G X μ ↔ ∀ Z : SigmaSublocale (Opens X), Invariant G Z →
      (ofMeasure μ).outerSub Z = 0 ∨ aeSub μ ≤ Z := by
  refine ⟨fun _ Z inv => outerSub_eq_zero_or_aeSub_le_of_invariant μ fit inv,
    fun h => ⟨fun {S} mS inv => ?_⟩⟩
  let T : Set X := ⋂ g : G, (g • ·) ⁻¹' S
  have mT : MeasurableSet T := .iInter fun g => measurable_const_smul g mS
  have eT : T =ᵐ[μ] S := by
    have all := ae_all_iff.mpr fun g : G => (inv g).mem_iff
    filter_upwards [all] with x hx
    refine ⟨fun k => (hx 1).mp (Set.mem_iInter.mp k 1), fun k =>
      Set.mem_iInter.mpr fun g => (hx g).mpr k⟩
  have k := h (ofSet T) (invariant_ofSet fun g => ?_)
  · rw [outerSub_ofSet, aeSub_le_ofSet_iff μ fit mT] at k
    have t : Filter.EventuallyEmptyOrUniv T (ae μ) :=
      Filter.eventuallyEmptyOrUniv_iff'.mpr (k.imp ae_eq_empty.mpr fun h => ae_eq_univ.mpr h)
    exact t.congr eT
  · ext x
    simp only [T, Set.mem_preimage, Set.mem_iInter]
    refine ⟨fun k h => ?_, fun k h => ?_⟩
    · have l := k (h * g⁻¹)
      rwa [← mul_smul, inv_mul_cancel_right] at l
    · rw [← mul_smul]
      exact k _

/-- **The random part is the least invariant sublocale that is not null.** -/
@[to_additive isLeast_aeSub_vadd]
theorem isLeast_aeSub [ErgodicSMul G X μ] (fit : IsFitted (Opens X)) (nz : μ ≠ 0) :
    IsLeast {Z : SigmaSublocale (Opens X) | Invariant G Z ∧ (ofMeasure μ).outerSub Z ≠ 0}
      (aeSub μ) := by
  refine ⟨⟨invariant_aeSub μ, fun e => nz ?_⟩, fun Z h =>
    (outerSub_eq_zero_or_aeSub_le_of_invariant μ fit h.1).resolve_left h.2⟩
  have k := outerSub_aeSub_inf μ ⊤
  rw [← ofSet_open, Opens.coe_top, ofSet_univ, inf_top_eq, e] at k
  exact Measure.measure_univ_eq_zero.mp k.symm

/-- The translates of a sublocale that is not null cover the random part. -/
@[to_additive]
theorem aeSub_le_iSup_smul [ErgodicSMul G X μ] (fit : IsFitted (Opens X))
    {Z : SigmaSublocale (Opens X)} (pos : (ofMeasure μ).outerSub Z ≠ 0) :
    aeSub μ ≤ ⨆ g : G, homeoIso (Homeomorph.smul g) Z := by
  refine (outerSub_eq_zero_or_aeSub_le_of_invariant μ fit
    (invariant_iSup_translates (G := G) Z)).resolve_left fun e => pos ?_
  refine le_zero_iff.mp ((outerSub_mono _ ?_).trans e.le)
  refine (le_of_eq ?_).trans (le_iSup _ (1 : G))
  have k := homeoIso_smul_smul (1 : G) 1 Z
  rw [mul_one] at k
  exact ((homeoIso _).injective k).symm

end Action
end SigmaValuation
