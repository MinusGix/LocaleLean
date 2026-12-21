/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Measure.ErgodicExit
import LocaleLean.Measure.EuclideanZeroOne
import Mathlib.Dynamics.Ergodic.Conservative

/-! # The exit condition for infinite measures

For countably many maps of a space with a locally finite measure, the exit
condition on opens says that each measurable set which the maps send into
itself is null or has null complement (`exits_iff_sets`). The maps need not
preserve the measure. Three cases follow.

* For a countable group the condition is ergodicity (`exits_iff_ergodicSMul`).
* For one measure-preserving map it is ergodicity **and** recurrence, in the
  sense of a conservative system (`exits_iff_ergodic_and_conservative`). A
  finite measure makes recurrence automatic. The translation of `ℤ` by one is
  ergodic for counting measure and does not satisfy the condition
  (`int_not_exits`).
* A countable dense set of translations of Euclidean space, closed under
  addition, satisfies it even if it is not a group (`exits_of_dense`).
-/

open scoped ENNReal
open TopologicalSpace MeasureTheory SigmaSublocale SigmaCompleteLattice

namespace SigmaValuation

section Sets
variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] (μ : Measure X)
  [SecondCountableTopology X] [IsLocallyFiniteMeasure μ]

theorem locallyNull_ofMeasure {Z : SigmaSublocale (Opens X)} :
    LocallyNull (ofMeasure μ) Z ↔ (ofMeasure μ).outerSub Z = 0 :=
  ⟨outerSub_eq_zero_of_local μ, fun h _ _ =>
    le_zero_iff.mp ((outerSub_mono _ inf_le_left).trans h.le)⟩

/-- **The exit condition in terms of sets.** -/
theorem exits_iff_sets [μ.OuterRegular] (fit : IsFitted (Opens X)) {ι : Type*} [Countable ι]
    {a : ι → Opens X →σ Opens X} (act : IsActing a) {f : ι → X → X}
    (rep : ∀ i U x, x ∈ a i U ↔ f i x ∈ U) :
    Exits (ofMeasure μ) a ↔
      ∀ S, MeasurableSet S → (∀ i, Set.MapsTo (f i) S S) → μ S = 0 ∨ μ Sᶜ = 0 := by
  rw [exits_iff fit act, randomPart_ofMeasure μ fit]
  simp only [locallyNull_ofMeasure]
  constructor
  · intro law S mS inv
    have k := law (ofSet S) fun i => le_pullback_of_forall _ _ _ fun U V r x hx =>
      (rep i U x).trans ((r _ (inv i hx)).trans (rep i V x).symm)
    rwa [outerSub_ofSet, aeSub_le_ofSet_iff μ fit mS] at k
  · intro law Z st
    rw [or_iff_not_imp_left]
    refine fun pos => fit _ _ fun U hU => (aeSub_le_openSub μ).mpr ?_
    have mG : MeasurableSet (⋂ i, (a i U : Set X)) :=
      .iInter fun i => (a i U).isOpen.measurableSet
    have fwd (i) : Set.MapsTo (f i) (⋂ i, (a i U : Set X)) (⋂ i, (a i U : Set X)) :=
      fun x hx => Set.mem_iInter.mpr fun j => by
        obtain ⟨k, hk⟩ := act.comp i j
        have l := Set.mem_iInter.mp hx k
        rw [SetLike.mem_coe, hk, rep] at l
        exact l
    rcases law _ mG fwd with h | h
    · exact (pos (outerSub_eq_zero_of_iInter μ (fun i => a i U) (st.le_openSub hU) h)).elim
    · obtain ⟨i, hi⟩ := act.one
      refine measure_mono_null (Set.compl_subset_compl.mpr fun x hx => ?_) h
      have k := Set.mem_iInter.mp hx i
      rwa [hi] at k

end Sets

/-! ### One map -/

section OneMap
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- For a measure-preserving map, the sets that it sends into themselves are
trivial exactly when it is ergodic and recurrent. -/
theorem forward_trivial_iff {f : X → X} (pres : MeasurePreserving f μ μ) :
    (∀ S, MeasurableSet S → Set.MapsTo f S S → μ S = 0 ∨ μ Sᶜ = 0) ↔
      Ergodic f μ ∧ Conservative f μ := by
  constructor
  · intro law
    refine ⟨.of_preimage_eq pres fun S mS inv => ?_, ⟨pres.quasiMeasurePreserving, ?_⟩⟩
    · rw [Filter.eventuallyEmptyOrUniv_iff']
      exact (law S mS fun x hx => by change x ∈ f ⁻¹' S; rwa [inv]).imp
        ae_eq_empty.mpr fun h => ae_eq_univ.mpr h
    · intro W mW pos
      by_contra! wander
      let S : Set X := ⋂ n : ℕ, f^[n] ⁻¹' Wᶜ
      have mS : MeasurableSet S := .iInter fun n => pres.measurable.iterate n mW.compl
      have fwd : Set.MapsTo f S S := fun x hx =>
        Set.mem_iInter.mpr fun n => Set.mem_iInter.mp hx (n + 1)
      have sub : W ⊆ f ⁻¹' S := fun x hx =>
        Set.mem_iInter.mpr fun n => wander x hx (n + 1) (Nat.succ_ne_zero n)
      refine pos ?_
      rcases law S mS fwd with h | h
      · refine measure_mono_null sub ?_
        rwa [pres.measure_preimage mS.nullMeasurableSet]
      · have sub' : W ⊆ Sᶜ := fun x hx hS => (show x ∉ W from Set.mem_iInter.mp hS 0) hx
        exact measure_mono_null sub' h
  · rintro ⟨erg, con⟩ S mS fwd
    have sub : S ⊆ f ⁻¹' S := fwd
    have mW : MeasurableSet (f ⁻¹' S \ S) := by
      have m : MeasurableSet (f ⁻¹' S) := pres.measurable mS
      measurability
    have stay (x) (hx : f x ∈ S) (n : ℕ) : f^[n + 1] x ∈ S := by
      rw [Function.iterate_succ_apply]
      exact fwd.iterate n hx
    have null : μ (f ⁻¹' S \ S) = 0 := by
      by_contra pos
      obtain ⟨x, hx, m, hm, back⟩ := con.exists_mem_iterate_mem mW.nullMeasurableSet pos
      obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
      exact back.2 (stay x hx.1 n)
    have inv : f ⁻¹' S =ᵐ[μ] S :=
      (ae_subset.mpr null).antisymm (.of_forall sub)
    exact (Filter.eventuallyEmptyOrUniv_iff'.mp
      (erg.aeconst_set mS.nullMeasurableSet inv)).imp ae_eq_empty.mp fun h => ae_eq_univ.mp h

omit [MeasurableSpace X] in
theorem mem_iterates [TopologicalSpace X] (f : C(X, X)) (n : ℕ) (U : Opens X) (x : X) :
    x ∈ iterates (comapHom f) n U ↔ f^[n] x ∈ U := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => exact ih (f x)

/-- **One map, any locally finite measure.** Every open that is not of full
measure is eventually left exactly when the map is ergodic and recurrent. -/
theorem exits_iff_ergodic_and_conservative [TopologicalSpace X] [BorelSpace X]
    [SecondCountableTopology X] [IsLocallyFiniteMeasure μ] [μ.OuterRegular]
    (fit : IsFitted (Opens X)) {f : C(X, X)} (pres : MeasurePreserving f μ μ) :
    Exits (ofMeasure μ) (iterates (comapHom f)) ↔ Ergodic f μ ∧ Conservative f μ := by
  rw [exits_iff_sets μ fit (iterates_acting _) (mem_iterates f), ← forward_trivial_iff pres]
  exact forall₂_congr fun S _ => imp_congr
    ⟨fun h => h 1, fun h n => h.iterate n⟩ Iff.rfl

end OneMap

/-! ### Groups -/

section Action
variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] (μ : Measure X)
  {G : Type*} [Group G] [MulAction G X] [ContinuousConstSMul G X]

/-- An additive group acting on opens. -/
def vaddOpens {G : Type*} [AddGroup G] [AddAction G X] [ContinuousConstVAdd G X] (g : G) :
    Opens X →σ Opens X :=
  comapHom ((Homeomorph.vadd g : X ≃ₜ X) : C(X, X))

/-- A group acting on opens. -/
@[to_additive existing]
def smulOpens (g : G) : Opens X →σ Opens X := comapHom ((Homeomorph.smul g : X ≃ₜ X) : C(X, X))

omit [MeasurableSpace X] [BorelSpace X] in
@[to_additive]
theorem smulOpens_acting : IsActing (smulOpens (G := G) (X := X)) := by
  refine ⟨⟨1, fun U => Opens.ext (Set.ext fun x => ?_)⟩,
    fun g h => ⟨h * g, fun U => Opens.ext (Set.ext fun x => ?_)⟩⟩
  · change (1 : G) • x ∈ U ↔ x ∈ U
    rw [one_smul]
  · change (h * g) • x ∈ U ↔ h • g • x ∈ U
    rw [mul_smul]

omit [MeasurableSpace X] [BorelSpace X] in
@[to_additive]
theorem stable_smulOpens {Z : SigmaSublocale (Opens X)} :
    Stable (smulOpens (G := G)) Z ↔ Invariant G Z :=
  ⟨invariant_of_le, fun h g => (h g).ge⟩

/-- **A countable group, any locally finite measure.** -/
@[to_additive]
theorem exits_iff_ergodicSMul [SecondCountableTopology X] [IsLocallyFiniteMeasure μ]
    [Countable G] [μ.OuterRegular] [SMulInvariantMeasure G X μ] (fit : IsFitted (Opens X)) :
    Exits (ofMeasure μ) (smulOpens (G := G)) ↔ ErgodicSMul G X μ := by
  rw [exits_iff fit smulOpens_acting, randomPart_ofMeasure μ fit, ergodicSMul_iff μ fit]
  simp only [locallyNull_ofMeasure, stable_smulOpens]

end Action
end SigmaValuation

/-! ### Translations -/

namespace Euclidean
open SigmaValuation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Translations by the members of a submonoid, on opens. -/
def translates (P : AddSubmonoid E) (p : P) : Opens E →σ Opens E :=
  comapHom ⟨((p : E) + ·), by fun_prop⟩

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem translates_acting (P : AddSubmonoid E) : IsActing (translates P) := by
  refine ⟨⟨0, fun U => Opens.ext (Set.ext fun x => ?_)⟩,
    fun p q => ⟨q + p, fun U => Opens.ext (Set.ext fun x => ?_)⟩⟩
  · change (0 : E) + x ∈ U ↔ x ∈ U
    rw [zero_add]
  · change (q : E) + p + x ∈ U ↔ (q : E) + (p + x) ∈ U
    rw [add_assoc]

/-- **Dense translations leave every open of less than full measure**, even if
none of them can be undone. -/
theorem exits_of_dense (P : AddSubmonoid E) [Countable P] (dense : Dense (P : Set E)) :
    Exits (ofMeasure (volume : Measure E)) (translates P) := by
  refine (exits_iff_sets volume fitted (translates_acting P)
    (f := fun p x => (p : E) + x) fun _ _ _ => Iff.rfl).mpr fun S mS fwd => ?_
  by_contra! pos
  obtain ⟨p, hp, x, hx, out⟩ := exists_dense_translate dense mS mS.compl pos.1 pos.2
  exact out (fwd ⟨p, hp⟩ hx)

/-- A sublocale that dense translations send into itself is null or contains
the random part. -/
theorem zero_one_submonoid (P : AddSubmonoid E) [Countable P] (dense : Dense (P : Set E))
    {Z : SigmaSublocale (Opens E)} (st : Stable (translates P) Z) :
    volumeSub E Z = 0 ∨ aeSub volume ≤ Z := by
  have k := (exits_iff fitted (translates_acting P)).mp (exits_of_dense P dense) Z st
  rwa [locallyNull_ofMeasure, randomPart_ofMeasure _ fitted] at k

end Euclidean

/-! ### Ergodic but not recurrent -/

namespace SigmaValuation

instance : IsLocallyFiniteMeasure (Measure.count : Measure ℤ) :=
  ⟨fun x => ⟨{x}, (isOpen_discrete _).mem_nhds rfl, by simp⟩⟩

instance : (Measure.count : Measure ℤ).OuterRegular :=
  ⟨fun A _ _ hr => ⟨A, subset_rfl, isOpen_discrete A, hr⟩⟩

/-- Adding one, on the integers. -/
def intSucc : C(ℤ, ℤ) := ⟨(· + 1), continuous_of_discreteTopology⟩

theorem intSucc_preserving : MeasurePreserving intSucc Measure.count Measure.count :=
  measurePreserving_add_right Measure.count 1

theorem intSucc_ergodic : Ergodic intSucc Measure.count := by
  refine .of_preimage_eq intSucc_preserving fun S _ inv => ?_
  have step (n : ℤ) : n + 1 ∈ S ↔ n ∈ S := Set.ext_iff.mp inv n
  have all (n : ℤ) : n ∈ S ↔ 0 ∈ S := by
    induction n using Int.induction_on with
    | zero => rfl
    | succ n ih => exact (step _).trans ih
    | pred n ih =>
      rw [← ih, ← step (-n - 1), sub_add_cancel]
  rw [Filter.eventuallyEmptyOrUniv_iff']
  by_cases h : (0 : ℤ) ∈ S
  · exact .inr (.of_eq (Set.eq_univ_of_forall fun n => (all n).mpr h))
  · exact .inl (.of_eq (Set.eq_empty_of_forall_notMem fun n hn => h ((all n).mp hn)))

/-- **Ergodicity is not enough for an infinite measure.** Adding one is ergodic
on the integers, but a positive integer stays positive. -/
theorem int_not_exits : ¬ Exits (ofMeasure (Measure.count : Measure ℤ))
    (iterates (comapHom intSucc)) := by
  intro h
  have k := (exits_iff_sets _ RegularFitted.isFitted_opens (iterates_acting _)
    (mem_iterates intSucc)).mp h (Set.Ioi 0) measurableSet_Ioi fun n => by
      refine Set.MapsTo.iterate (fun x hx => ?_) n
      change (0 : ℤ) < x + 1
      have : (0 : ℤ) < x := hx
      omega
  rw [Measure.count_eq_zero_iff, Measure.count_eq_zero_iff] at k
  rcases k with k | k
  · exact (k ▸ (show (1 : ℤ) ∈ Set.Ioi 0 from Set.mem_Ioi.mpr one_pos) : (1 : ℤ) ∈ (∅ : Set ℤ))
  · exact (k ▸ (show (0 : ℤ) ∈ (Set.Ioi 0)ᶜ from fun h => lt_irrefl _ (Set.mem_Ioi.mp h)) :
      (0 : ℤ) ∈ (∅ : Set ℤ))

end SigmaValuation
