/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.ComplementedRandom
import LocaleLean.Integration.FiniteReduction
import LocaleLean.SigmaSublocale.CompletionTest
import LocaleLean.Congruence.Frame

/-! # A complete intrinsic test for arbitrary laws on fitted σ-frames

The bounded-join completion must admit countable reduction of meets
equal to bottom, since every sublocale lattice does. This condition
alone suffices for the canonical interval representation. No basis,
local envelope or complement of the random part is assumed.
-/

namespace Order.BoundedJoinIdeal
open SigmaSublocale
variable {X M : Type*} [SigmaFrame X] [CompleteLattice M]
  {P : Set (SigmaSublocale X)} {R : SigmaSublocale X} (lower : IsLowerSet P)
  (closed : CountablyClosed P) (out : OutsideCovered P R)
  (e : M ≃o Set.Iic R) (gen : GeneratedByCountableSubcovers M)

/-- The comparison needed by the abstract coframe theorem holds for
all σ-frames. Principal congruences suffice. -/
theorem complemented_separate (a b : SigmaSublocale X)
    (h : ∀ v, IsComplemented v → b ≤ v → a ≤ v) : a ≤ b :=
  fun x y r => le_principalCongr_iff.mp
    (h _ ⟨_,principalCongr_isCompl_general x y⟩ (le_principalCongr_iff.mpr r))

/-- A selecting relative interval suffices whenever the dual of the
proposed completion passes the Lindelöf test. -/
noncomputable def sublocaleInterval (red : CountableMeetsAt (⊥ : BoundedJoinIdeal P)) :
    Set.Iic (SupSet.sSup P) ≃o BoundedJoinIdeal P :=
  intervalIsoOfTest lower closed out red complemented_separate e gen

include lower closed out e gen in
theorem test_iff_boundedOff :
    CountableMeetsAt (⊥ : BoundedJoinIdeal P) ↔ BoundedOff P R := by
  refine ⟨boundedOff_of_countableMeets lower closed out, fun bound => ?_⟩
  let f := intervalIsoOfLocal lower
    (le_of_boundedOff lower closed out complemented_separate bound e gen)
  exact countableMeets_bot.map_bot ((comapOrderIso _).trans f)

end Order.BoundedJoinIdeal

namespace SigmaValuation
open Order BoundedJoinIdeal SigmaSublocale Random SigmaCompleteLattice
variable {X : Type*} [SigmaFrame X] (μ : SigmaValuation X)

/-- The input to this test is just the null order. -/
def CompletionTest : Prop := CountableMeetsAt (⊥ : BoundedJoinIdeal μ.nullPieces)

/-- A necessary condition even for representation by some other σ-frame. -/
theorem test_of_iso {Y : Type*} [SigmaFrame Y]
    (e : SigmaSublocale Y ≃o BoundedJoinIdeal μ.nullPieces) : μ.CompletionTest :=
  countableMeets_bot.map_bot e

/-- The intrinsic test forces a single σ-finite open containing
every null piece. No fittedness or upper bound on total mass is used. -/
theorem finite_cover_of_test (test : μ.CompletionTest) :
    ∃ u : ℕ → X, (∀ i, μ (u i) ≠ ⊤) ∧
      SupSet.sSup μ.nullPieces ≤ openSub (σSup u) := by
  let f (v : X) := trace μ.nullPieces_lower (closedSub v)
  let S := f '' {v | μ v ≠ ⊤}
  have glb : IsGLB S ⊥ := by
    refine ⟨fun _ _ => bot_le, fun I h p hp => ?_⟩
    have z : μ.outerSub p.val = 0 := p.property
    obtain ⟨v,le,fin⟩ := exists_finite_mem_of_outerFilter_lt_top
      (μ := μ) (F := OpenFilter.neighFilter p.val) (z.trans_lt ENNReal.zero_lt_top)
    have m : p.val ≤ closedSub v := h (Set.mem_image_of_mem f fin.ne) hp
    have eq := (le_inf le m).trans (openSub_inf_closedSub_eq_bot v).le
    exact (mem_bot_iff p).mpr fun _ => eq.trans bot_le
  obtain ⟨T,sub,ct,bot⟩ := test S glb
  have choose (i : T) : ∃ v, μ v ≠ ⊤ ∧ f v = i.val := sub i.property
  choose v fin eq using choose
  have : Countable T := ct.to_subtype
  obtain ⟨u,hu⟩ := ((Set.countable_range v).insert ⊥).exists_eq_range
    (Set.insert_nonempty _ _)
  refine ⟨u, ?_, _root_.sSup_le ?_⟩
  · intro i
    have hi := hu.symm.subset (Set.mem_range_self i)
    rcases Set.mem_insert_iff.mp hi with h | ⟨j,h⟩
    · rw [h,μ.map_bot]; exact ENNReal.zero_ne_top
    rw [← h]; exact fin j
  intro A z
  let p : μ.nullPieces := ⟨A ⊓ closedSub (σSup u),μ.nullPieces_lower inf_le_left z⟩
  have zero : principal p ≤ ⊥ := by
    apply bot.2
    intro J hj
    let i : T := ⟨J,hj⟩
    rw [← show f (v i) = J from eq i]
    apply principal_le_iff.mpr
    obtain ⟨j,e⟩ := hu.subset (Set.mem_insert_of_mem ⊥ (Set.mem_range_self i))
    exact (show p.val ≤ closedSub (v i) from inf_le_right.trans
      (closedSub_anti (e ▸ le_σSup u j)))
  have kill := (mem_bot_iff _).mp (principal_le_iff.mp zero) ⟨⊥,μ.outerSub_bot⟩
  exact (openSub_isCompl_closedSub _).le_left_iff.mpr (disjoint_iff.mpr (bot_unique kill))

theorem sigmaFinite_of_test_of_cover (test : μ.CompletionTest)
    (cover : SupSet.sSup μ.nullPieces = ⊤) : μ.IsSigmaFiniteValuation := by
  obtain ⟨u,fin,le⟩ := μ.finite_cover_of_test test
  rw [cover,← openSub_top,openSub_le_openSub_iff] at le
  exact μ.sigmaFinite_of_cover u fin (top_unique le)

/-- The largest region disjoint from every complemented null.
This definition still works when total mass is infinite. -/
def nullCore : SigmaSublocale X :=
  InfSet.sInf {v | ∃ k, IsCompl v k ∧ k ∈ μ.nullPieces}

theorem le_nullCore_iff (A : SigmaSublocale X) :
    A ≤ μ.nullCore ↔ ∀ v k, IsCompl v k → k ∈ μ.nullPieces → A ≤ v :=
  ⟨fun h v k c z => h.trans (_root_.sInf_le ⟨k,c,z⟩),
    fun h => _root_.le_sInf (by rintro v ⟨k,c,z⟩; exact h v k c z)⟩

theorem outsideCovered_core : OutsideCovered μ.nullPieces μ.nullCore :=
  fun a _ => (μ.le_nullCore_iff a).mpr

variable (fit : IsFitted X)
include fit

section
variable [IsFiniteValuation μ]

/-- A part disjoint from every complemented null belongs to Ran. -/
theorem le_ran_of_complemented_null :
    ∀ A, (∀ v k, IsCompl v k → k ∈ μ.nullPieces → A ≤ v) → A ≤ ran μ := by
  intro A h
  apply fit
  intro v le
  apply h _ _ (openSub_isCompl_closedSub v)
  change μ.outerSub (closedSub v) = 0
  rw [μ.outerSub_closedSub fit, (ran_le_openSub_iff μ fit _).mp le, tsub_self]

theorem nullCore_eq_ran : μ.nullCore = ran μ := by
  refine le_antisymm (μ.le_ran_of_complemented_null fit _ ((μ.le_nullCore_iff _).mp le_rfl))
    ((μ.le_nullCore_iff _).mpr fun v k c z => ?_)
  apply (Random.null_iff_rareAt μ fit k).mp z
  rw [c.symm.sup_eq_top]
  exact le_top

end

section
variable [IsSigmaFiniteValuation μ]

theorem nullCore_generated :
    GeneratedByCountableSubcovers (SigmaSublocale μ.nullCore.Quotient) := by
  obtain ⟨ν,fin,eq⟩ := μ.exists_finite_nullPieces
  have core : μ.nullCore = ran ν := by
    rw [← ν.nullCore_eq_ran fit]
    unfold nullCore
    rw [eq]
  rw [core]
  exact (quotientValuation_faithful ν fit).generated

theorem null_iff_rareAt_core (A : SigmaSublocale X) :
    μ.outerSub A = 0 ↔ RareAt μ.nullCore A := by
  obtain ⟨ν,fin,eq⟩ := μ.exists_finite_nullPieces
  change A ∈ μ.nullPieces ↔ _
  unfold nullCore
  rw [← eq]
  change ν.outerSub A = 0 ↔ RareAt ν.nullCore A
  rw [ν.nullCore_eq_ran fit, Random.null_iff_rareAt ν fit]

theorem nullDetects_iff_no_boolean_core :
    μ.NullDetects ↔ ∀ u : μ.nullCore.Quotient, (closedSub u).IsBoolean → u = ⊤ := by
  obtain ⟨ν,fin,eq⟩ := μ.exists_finite_nullPieces
  have core : μ.nullCore = ran ν := by
    rw [← ν.nullCore_eq_ran fit]
    unfold nullCore
    rw [eq]
  rw [core, ← ν.nullDetects_iff_no_boolean fit]
  change (∀ A, A ≠ ⊥ → ∃ N ≤ A, N ≠ ⊥ ∧ N ∈ μ.nullPieces) ↔
    (∀ A, A ≠ ⊥ → ∃ N ≤ A, N ≠ ⊥ ∧ N ∈ ν.nullPieces)
  rw [eq]

theorem le_join_null_iff_sigmaFinite (basis : SigmaFrame.HasCountableBasis X)
    (A : SigmaSublocale X) :
    A ≤ SupSet.sSup μ.nullPieces ↔ ∀ P ≤ A, IsAtom P → μ.outerSub P = 0 := by
  obtain ⟨ν,fin,eq⟩ := μ.exists_finite_nullPieces
  change A ≤ SupSet.sSup μ.nullPieces ↔ ∀ P ≤ A, IsAtom P → P ∈ μ.nullPieces
  rw [← eq]
  exact ν.le_join_null_iff basis fit A

/-- Every ideal with no nonempty member in the core has a common null
bound exactly when the completion test passes. -/
theorem completionTest_iff_boundedOff :
    μ.CompletionTest ↔ BoundedOff μ.nullPieces μ.nullCore :=
  test_iff_boundedOff μ.nullPieces_lower μ.nullPieces_closed μ.outsideCovered_core
    (comapOrderIso _) (μ.nullCore_generated fit)

end

/-- The completion test supplies a countably selecting interval,
even when the law on the whole space is not σ-finite. -/
theorem exists_selecting_region (test : μ.CompletionTest) :
    ∃ R : SigmaSublocale X, OutsideCovered μ.nullPieces R ∧
      GeneratedByCountableSubcovers (SigmaSublocale R.Quotient) := by
  obtain ⟨u,fin,cover⟩ := μ.finite_cover_of_test test
  obtain ⟨ν,f,eq⟩ := μ.finite_on_cover u fin
  refine ⟨ran ν, ?_, (quotientValuation_faithful ν fit).generated⟩
  intro A le h
  apply ν.le_ran_of_complemented_null fit
  intro v k c z
  have comp := c.symm.inf_sup (openSub_isCompl_closedSub (σSup u))
  have sub := h _ _ comp.symm ((eq _ inf_le_right).mp (ν.nullPieces_lower inf_le_left z))
  apply c.le_left_iff.mpr
  have dis := comp.symm.le_left_iff.mp sub
  rw [disjoint_iff, ← inf_assoc, inf_right_comm,
    inf_eq_left.mpr (le.trans cover)] at dis
  exact disjoint_iff.mpr dis

omit fit in
/-- The representation uses the canonical trace and its inverse is
the ambient join. -/
noncomputable def testedInterval (test : μ.CompletionTest) :
    Set.Iic (SupSet.sSup μ.nullPieces) ≃o BoundedJoinIdeal μ.nullPieces :=
  let h := (μ.exists_selecting_region fit test).choose_spec
  sublocaleInterval μ.nullPieces_lower μ.nullPieces_closed h.1
    (comapOrderIso _) h.2 test

theorem testedInterval_apply (test : μ.CompletionTest) (A : Set.Iic (SupSet.sSup μ.nullPieces)) :
    μ.testedInterval fit test A = trace μ.nullPieces_lower A.val := rfl

theorem testedInterval_symm (test : μ.CompletionTest) (I : BoundedJoinIdeal μ.nullPieces) :
    ((μ.testedInterval fit test).symm I).val = I.realize := rfl

theorem completionTest_iff_interval :
    μ.CompletionTest ↔
      Nonempty (Set.Iic (SupSet.sSup μ.nullPieces) ≃o BoundedJoinIdeal μ.nullPieces) :=
  ⟨fun t => ⟨μ.testedInterval fit t⟩,
    fun ⟨e⟩ => μ.test_of_iso ((comapOrderIso _).trans e)⟩

omit fit in
theorem completionTest_iff_sublocale_lattice {X : Type u} [SigmaFrame X]
    (ν : SigmaValuation X) (fitted : IsFitted X) :
    ν.CompletionTest ↔
      ∃ Y : Type u, ∃ _ : SigmaFrame Y,
        Nonempty (SigmaSublocale Y ≃o BoundedJoinIdeal ν.nullPieces) :=
  ⟨fun t => ⟨_,inferInstance,⟨(comapOrderIso _).trans (ν.testedInterval fitted t)⟩⟩,
    fun ⟨_,_,⟨e⟩⟩ => ν.test_of_iso e⟩

omit fit in
noncomputable def testedReconstruction (test : μ.CompletionTest) (det : μ.NullDetects) :
    SigmaSublocale X ≃o BoundedJoinIdeal μ.nullPieces :=
  let le (A : SigmaSublocale X) : A ≤ SupSet.sSup μ.nullPieces :=
    det.le fit fun _ _ null => _root_.le_sSup null
  let e : SigmaSublocale X ≃o Set.Iic (SupSet.sSup μ.nullPieces) :=
    ⟨⟨fun A => ⟨A,le A⟩,Subtype.val,fun _ => rfl,fun _ => rfl⟩,Iff.rfl⟩
  e.trans (μ.testedInterval fit test)

theorem testedReconstruction_apply (test : μ.CompletionTest) (det : μ.NullDetects)
    (A : SigmaSublocale X) :
    μ.testedReconstruction fit test det A = trace μ.nullPieces_lower A := rfl

/-- Under detection even an arbitrary unmarked isomorphism exists iff
the canonical trace works. -/
theorem completionTest_iff_full (det : μ.NullDetects) :
    μ.CompletionTest ↔ Nonempty (SigmaSublocale X ≃o BoundedJoinIdeal μ.nullPieces) :=
  ⟨fun h => ⟨μ.testedReconstruction fit h det⟩,fun ⟨e⟩ => μ.test_of_iso e⟩

/-- Two independent obstructions to full reconstruction by traces. -/
theorem trace_bijective_iff :
    Function.Bijective (trace μ.nullPieces_lower) ↔ μ.CompletionTest ∧ μ.NullDetects := by
  constructor
  · intro h
    have det := (μ.nullDetects_iff_injective fit).mpr h.1
    have iff (a b) : trace μ.nullPieces_lower a ≤ trace μ.nullPieces_lower b ↔ a ≤ b :=
      ⟨fun l => det.le fit fun y le n => l (show (⟨y,n⟩ : μ.nullPieces) ∈
        (trace μ.nullPieces_lower a).val from le), fun le _ hx => le_trans hx le⟩
    exact ⟨μ.test_of_iso (OrderIso.ofSurjective
      (OrderEmbedding.ofMapLEIff (trace μ.nullPieces_lower) iff) h.2),det⟩
  rintro ⟨test,det⟩
  exact (μ.testedReconstruction fit test det).bijective

theorem completionTest_iff_surjective (det : μ.NullDetects) :
    μ.CompletionTest ↔ Function.Surjective (trace μ.nullPieces_lower) := by
  have inj := (μ.nullDetects_iff_injective fit).mp det
  have h := μ.trace_bijective_iff fit
  rw [and_iff_left det] at h
  exact ⟨fun t => (h.mpr t).2, fun sur => h.mp ⟨inj,sur⟩⟩

/-- σ-finiteness is necessary for full reconstruction by this completion. -/
theorem trace_bijective_iff_no_boolean :
    Function.Bijective (trace μ.nullPieces_lower) ↔ μ.CompletionTest ∧
      μ.IsSigmaFiniteValuation ∧
      ∀ u : μ.nullCore.Quotient, (closedSub u).IsBoolean → u = ⊤ := by
  rw [μ.trace_bijective_iff fit]
  constructor
  · rintro ⟨test,det⟩
    have fin := μ.sigmaFinite_of_test_of_cover test
      (top_unique (det.le fit fun _ _ z => _root_.le_sSup z))
    exact ⟨test,fin,(μ.nullDetects_iff_no_boolean_core fit).mp det⟩
  rintro ⟨test,fin,h⟩
  exact ⟨test,(μ.nullDetects_iff_no_boolean_core fit).mpr h⟩

end SigmaValuation
