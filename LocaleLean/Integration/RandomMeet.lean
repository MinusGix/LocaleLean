/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.CommonSupport
import LocaleLean.Integration.NullStructure
import LocaleLean.Congruence.CountableCover
import LocaleLean.Measure.AlmostEverywhere

/-! # When do random parts meet?

Take any family of finite measures on a second countable regular space. Their
random parts have a common nonempty part exactly when some nonempty closed set
`F` is charged everywhere by every one of the measures: an open set that meets
`F` meets it in positive measure (`iInf_ran_ne_bot_iff`).

The measures may be mutually singular. What matters is the topology of their
supports, and the measures of the family need not be ergodic.

The common part is the join of the smallest dense parts of all such `F`
(`iInf_ran_eq_sSup`). If it is null for one of the measures, no nonzero finite
measure lives on it (`eq_zero_of_ran_le_iInf`).
-/

open scoped ENNReal
open SigmaSublocale SigmaCompleteLattice SigmaValuation
namespace Random.CommonSupport

section Pointfree
variable {X : Type*} [SigmaFrame X]

/-- The pointfree criterion. The open `U` is the complement of `F`. -/
theorem iInf_ran_eq_bot_iff (fit : IsFitted X)
    (principal : SigmaFrame.HasPrincipalIdeals X)
    {ι : Type*} (μ : ι → SigmaValuation X) [∀ i, IsFiniteValuation (μ i)] :
    ⨅ i, ran (μ i) = ⊥ ↔ ∀ U, (∀ i, FullOn (μ i) U) → U = ⊤ := by
  constructor
  · intro e U h
    have le : clearCongr (SigmaIdeal.principal U) ≤ ⊥ := e ▸ _root_.le_iInf fun i =>
      (support_iff fit (μ i) U).mpr (h i)
    exact top_unique ((clearCongr_rel_bot _ ⊤).mp (le ⊥ ⊤ trivial))
  · intro h
    refine bot_unique ((le_iff_clearCongr _ _).mpr fun I le => ?_)
    obtain ⟨U, hU, greatest⟩ := principal I
    obtain rfl : I = SigmaIdeal.principal U :=
      le_antisymm greatest fun _ le => I.down_closed le hU
    have t := h U fun i => (support_iff fit (μ i) U).mp (le.trans (_root_.iInf_le _ i))
    intro a b _
    rw [t]
    exact fun x => iff_of_true le_top le_top

/-- **What the common part consists of.** It is the join of the smallest dense
parts of the closed sublocales charged everywhere by every one of the valuations. -/
theorem iInf_ran_eq_sSup (fit : IsFitted X) (principal : SigmaFrame.HasPrincipalIdeals X)
    {ι : Type*} (μ : ι → SigmaValuation X) [∀ i, IsFiniteValuation (μ i)] :
    ⨅ i, ran (μ i) = SupSet.sSup {Y : SigmaSublocale X |
      ∃ U, (∀ i, FullOn (μ i) U) ∧ clearCongr (SigmaIdeal.principal U) = Y} := by
  apply le_antisymm
  · refine (le_iff_clearCongr _ _).mpr fun I le => ?_
    obtain ⟨U, hU, greatest⟩ := principal I
    obtain rfl : I = SigmaIdeal.principal U :=
      le_antisymm greatest fun _ le => I.down_closed le hU
    exact SigmaSublocale.le_sSup ⟨U, fun i =>
      (support_iff fit (μ i) U).mp (le.trans (_root_.iInf_le _ i)), rfl⟩
  · refine _root_.sSup_le ?_
    rintro _ ⟨U, h, rfl⟩
    exact _root_.le_iInf fun i => (support_iff fit (μ i) U).mpr (h i)

/-- **A null common part carries no law.** If the common part is null for one of
the valuations, every finite valuation whose random part lies in it is zero. -/
theorem eq_zero_of_ran_le_iInf (fit : IsFitted X) {ι : Type*} (μ : ι → SigmaValuation X)
    [∀ i, IsFiniteValuation (μ i)] (κ : SigmaValuation X) [IsFiniteValuation κ]
    (le : ran κ ≤ ⨅ i, ran (μ i)) (i : ι) (null : (μ i).outerSub (⨅ i, ran (μ i)) = 0) :
    κ ⊤ = 0 := by
  have z := (ran_le_iff_null _ fit _).mp (le.trans (_root_.iInf_le _ i)) _ null
  have k := (outerSub_mono κ le).trans z.le
  rw [ran_measure _ fit] at k
  exact le_zero_iff.mp k

end Pointfree

open TopologicalSpace MeasureTheory
variable {X : Type*} [TopologicalSpace X] [SecondCountableTopology X]

theorem opens_countable_basis : SigmaFrame.HasCountableBasis (Opens X) := by
  obtain ⟨b, cb, -, hb⟩ := exists_countable_basis X
  obtain ⟨g, hg⟩ := (cb.insert ∅).exists_eq_range (Set.insert_nonempty _ _)
  have op (n) : IsOpen (g n) := by
    rcases (hg ▸ Set.mem_range_self n : g n ∈ insert ∅ b) with h | h
    · rw [h]; exact isOpen_empty
    · exact hb.isOpen h
  refine ⟨fun n => ⟨g n, op n⟩, fun A U h x hx => ?_⟩
  obtain ⟨B, hB, xB, sub⟩ := hb.exists_subset_of_mem_open hx A.isOpen
  obtain ⟨n, rfl⟩ : B ∈ Set.range g := hg ▸ Set.mem_insert_of_mem _ hB
  exact h n sub xB

variable [MeasurableSpace X] [BorelSpace X]

omit [SecondCountableTopology X] in
/-- Relative full support, in terms of the closed set. -/
theorem fullOn_iff (m : Measure X) [IsFiniteMeasure m] (U : Opens X) :
    FullOn (ofMeasure m) U ↔
      ∀ W : Opens X, ((W : Set X) ∩ (U : Set X)ᶜ).Nonempty → m (W ∩ (U : Set X)ᶜ) ≠ 0 := by
  have key (W : Opens X) :
      ofMeasure m W = ofMeasure m (W ⊓ U) ↔ m ((W : Set X) ∩ (U : Set X)ᶜ) = 0 := by
    have e := measure_inter_add_sdiff (μ := m) (W : Set X) U.isOpen.measurableSet
    change m W = m ((W : Set X) ∩ U) ↔ m ((W : Set X) \ U) = 0
    rw [← e]
    constructor
    · intro h
      exact (ENNReal.add_right_inj (MeasureTheory.measure_ne_top m _)).mp
        (h.trans (add_zero _).symm)
    · intro h
      rw [h, add_zero]
  refine forall_congr' fun W => ?_
  rw [key, ← Set.sdiff_eq, Set.sdiff_nonempty]
  exact ⟨fun h n z => n (h z), fun h z => not_not.mp fun n => h n z⟩

/-- **When random parts meet.** -/
theorem iInf_ran_ne_bot_iff (fit : IsFitted (Opens X)) {ι : Type*} (m : ι → Measure X)
    [∀ i, IsFiniteMeasure (m i)] :
    ⨅ i, ran (ofMeasure (m i)) ≠ ⊥ ↔
      ∃ F : Set X, IsClosed F ∧ F.Nonempty ∧
        ∀ i, ∀ W, IsOpen W → (W ∩ F).Nonempty → m i (W ∩ F) ≠ 0 := by
  rw [Ne, iInf_ran_eq_bot_iff fit opens_countable_basis.principalIdeals]
  push Not
  simp only [fullOn_iff]
  constructor
  · rintro ⟨U, h, ne⟩
    refine ⟨(U : Set X)ᶜ, U.isOpen.isClosed_compl, ?_, fun i W oW => h i ⟨W, oW⟩⟩
    by_contra e
    exact ne (Opens.ext (Set.compl_empty_iff.mp (Set.not_nonempty_iff_eq_empty.mp e)))
  · rintro ⟨F, cF, ⟨x, hx⟩, h⟩
    refine ⟨⟨Fᶜ, cF.isOpen_compl⟩, fun i W => ?_, fun e => ?_⟩
    · change ((W : Set X) ∩ Fᶜᶜ).Nonempty → m i ((W : Set X) ∩ Fᶜᶜ) ≠ 0
      rw [compl_compl]
      exact h i W W.isOpen
    · have k : x ∈ (⟨Fᶜ, cF.isOpen_compl⟩ : Opens X) := by rw [e]; trivial
      exact k hx

/-- Two measures. -/
theorem ran_inf_ne_bot_iff_support (fit : IsFitted (Opens X)) (m n : Measure X)
    [IsFiniteMeasure m] [IsFiniteMeasure n] :
    ran (ofMeasure m) ⊓ ran (ofMeasure n) ≠ ⊥ ↔
      ∃ F : Set X, IsClosed F ∧ F.Nonempty ∧
        ∀ W, IsOpen W → (W ∩ F).Nonempty → m (W ∩ F) ≠ 0 ∧ n (W ∩ F) ≠ 0 := by
  let κ : Bool → Measure X := fun b => b.rec n m
  have fin (b : Bool) : IsFiniteMeasure (κ b) := by cases b <;> assumption
  have k := @iInf_ran_ne_bot_iff X _ _ _ _ fit Bool κ fin
  rw [iInf_bool_eq] at k
  refine k.trans (exists_congr fun F => and_congr_right fun _ => and_congr_right fun _ => ?_)
  rw [Bool.forall_bool]
  exact ⟨fun h W oW ne => ⟨h.2 W oW ne, h.1 W oW ne⟩,
    fun h => ⟨fun W oW ne => (h W oW ne).2, fun W oW ne => (h W oW ne).1⟩⟩

end Random.CommonSupport
