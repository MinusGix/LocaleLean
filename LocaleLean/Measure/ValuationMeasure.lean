/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.CantorSpace
import LocaleLean.Integration.BorelCantelli
import LocaleLean.SigmaSublocale.OfSet
import Mathlib.MeasureTheory.OuterMeasure.Induced

/-! # Valuations on opens are Borel measures

On a second countable regular space every σ-valuation on the opens is the restriction of a
Borel measure (`exists_measure`). No finiteness is assumed. A finite Borel measure is
determined by its values on opens (`measure_ext_opens`).

The measure of a set is the infimum of the values of the opens that contain it. An open set
`s` satisfies Carathéodory's condition because it is an increasing union of opens whose
closures lie in `s`.
-/

open TopologicalSpace MeasureTheory SigmaCompleteLattice Set
open scoped ENNReal

namespace SigmaValuation
variable {X : Type*} [TopologicalSpace X]

/-- Every open set is an increasing union of opens whose closures it contains. -/
theorem exists_closure_exhaustion [SecondCountableTopology X] [RegularSpace X] (W : Opens X) :
    ∃ V : ℕ → Opens X, Monotone V ∧ (∀ n, closure (V n : Set X) ⊆ W) ∧ σSup V = W := by
  let T : Set (Set X) := insert ∅ {b ∈ countableBasis X | closure b ⊆ W}
  have cT : T.Countable := ((countable_countableBasis X).mono (sep_subset _ _)).insert _
  obtain ⟨u, hu⟩ := cT.exists_eq_range ⟨∅, mem_insert _ _⟩
  have mem (n) : u n ∈ T := hu ▸ mem_range_self n
  have open' (n) : IsOpen (u n) := by
    rcases mem n with h | h
    · rw [h]; exact isOpen_empty
    · exact isOpen_of_mem_countableBasis h.1
  have sub (n) : closure (u n) ⊆ W := by
    rcases mem n with h | h
    · rw [h, closure_empty]; exact empty_subset _
    · exact h.2
  refine ⟨fun n => ⟨⋃ i ∈ Set.Iic n, u i, isOpen_biUnion fun i _ => open' i⟩,
    fun m n h => biUnion_subset_biUnion_left (Iic_subset_Iic.mpr h), fun n => ?_, ?_⟩
  · change closure (⋃ i ∈ Set.Iic n, u i) ⊆ W
    rw [(finite_Iic n).closure_biUnion]
    exact iUnion₂_subset fun i _ => sub i
  · refine le_antisymm (σSup_le _ _ fun n => ?_) fun x hx => ?_
    · exact iUnion₂_subset fun i _ => subset_closure.trans (sub i)
    · obtain ⟨b, hb, xb, cb⟩ := (isBasis_countableBasis X).exists_closure_subset
        (W.isOpen.mem_nhds hx)
      have : b ∈ range u := hu ▸ mem_insert_of_mem _ ⟨hb, cb⟩
      obtain ⟨n, rfl⟩ := this
      exact SigmaSublocale.mem_σSup.mpr ⟨n, mem_iUnion₂.mpr ⟨n, mem_Iic.mpr le_rfl, xb⟩⟩

variable [MeasurableSpace X] [BorelSpace X]

/-- **Every valuation on opens is a Borel measure.** -/
theorem exists_measure [SecondCountableTopology X] [RegularSpace X]
    (ρ : SigmaValuation (Opens X)) : ∃ m : Measure X, ofMeasure m = ρ := by
  let i (s : Set X) (hs : IsOpen s) : ℝ≥0∞ := ρ ⟨s, hs⟩
  have i0 : i ∅ isOpen_empty = 0 := ρ.map_bot
  have PU ⦃f : ℕ → Set X⦄ (hf : ∀ n, IsOpen (f n)) : IsOpen (⋃ n, f n) := isOpen_iUnion hf
  have sub ⦃f : ℕ → Set X⦄ (hf : ∀ n, IsOpen (f n)) :
      i (⋃ n, f n) (PU hf) ≤ ∑' n, i (f n) (hf n) := by
    have e : (⟨⋃ n, f n, PU hf⟩ : Opens X) = σSup fun n => (⟨f n, hf n⟩ : Opens X) := by
      ext x
      exact mem_iUnion.trans
        (SigmaSublocale.mem_σSup (f := fun n => (⟨f n, hf n⟩ : Opens X))).symm
    change ρ _ ≤ _
    rw [e]
    exact LocaleLean.Integration.TailLaw.countable_subadditive _ ρ
  have mono ⦃s t : Set X⦄ (hs : IsOpen s) (ht : IsOpen t) (h : s ⊆ t) : i s hs ≤ i t ht :=
    ρ.mono h
  let o := inducedOuterMeasure i isOpen_empty i0
  have eq (U : Opens X) : o U = ρ U := inducedOuterMeasure_eq' PU sub mono U.isOpen
  have cara (s : Set X) (hs : IsOpen s) : MeasurableSet[o.caratheodory] s := by
    refine (inducedOuterMeasure_caratheodory PU sub mono s).mpr fun t ht => ?_
    change o _ + o _ ≤ o _
    obtain ⟨V, mV, cV, eV⟩ := exists_closure_exhaustion ⟨t ∩ s, ht.inter hs⟩
    have h1 : o (t ∩ s) = ⨆ n, ρ (V n) := by
      rw [← ρ.σcontinuous mV, eV]; exact eq ⟨t ∩ s, ht.inter hs⟩
    rw [h1, ENNReal.iSup_add]
    refine iSup_le fun n => ?_
    let D : Opens X := ⟨t \ closure (V n : Set X), ht.sdiff isClosed_closure⟩
    have h2 : o (t \ s) ≤ ρ D := by
      rw [← eq D]
      exact o.mono (sdiff_subset_sdiff_right ((cV n).trans inter_subset_right))
    have dis : V n ⊓ D = ⊥ := by
      ext x
      exact ⟨fun h => (h.2.2 (subset_closure h.1)).elim, fun h => h.elim⟩
    have m := ρ.modular (V n) D
    rw [dis, ρ.map_bot, add_zero] at m
    calc _ ≤ ρ (V n) + ρ D := add_le_add_right h2 _
      _ = ρ (V n ⊔ D) := m
      _ ≤ ρ ⟨t, ht⟩ := ρ.mono (union_subset
        (subset_closure.trans ((cV n).trans inter_subset_left)) sdiff_subset)
      _ = o t := (eq ⟨t, ht⟩).symm
  have le : ‹MeasurableSpace X› ≤ o.caratheodory := by
    rw [BorelSpace.measurable_eq (α := X)]
    exact MeasurableSpace.generateFrom_le cara
  refine ⟨o.toMeasure le, SigmaValuation.ext fun U => ?_⟩
  exact (toMeasure_apply o le U.isOpen.measurableSet).trans (eq U)

/-- Finite Borel measures with the same values on opens are equal. -/
theorem measure_ext_opens {m l : Measure X} [IsFiniteMeasure m]
    (h : ofMeasure m = ofMeasure l) : m = l := by
  have e (U : Set X) (hU : IsOpen U) : m U = l U :=
    congrArg (fun ρ : SigmaValuation (Opens X) => ρ ⟨U, hU⟩) h
  exact ext_of_generate_finite _ (BorelSpace.measurable_eq (α := X)) isPiSystem_isOpen
    (fun U hU => e U hU) (e _ isOpen_univ)

/-- The measure of a finite valuation is finite. -/
theorem isFiniteMeasure_of {m : Measure X} (h : ofMeasure m ⊤ ≠ ⊤) : IsFiniteMeasure m :=
  ⟨lt_top_iff_ne_top.mpr h⟩

end SigmaValuation
