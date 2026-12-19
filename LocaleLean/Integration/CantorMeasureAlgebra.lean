/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.AlarmHierarchy
import LocaleLean.Integration.ObservationInterior
import LocaleLean.Integration.MeasureAlgebraSymmetry

/-! # One fair-coin measure algebra, many logics of observation

The alarm has empty open negation but its Boolean complement has mass at
least half. The entire order of selective alarm refinements appears as
different markings on one fixed classical measure algebra.
-/

open scoped LocaleIntegral ENNReal
namespace CantorSpace.EventLogic
open LocaleLean.Integration LocaleLean.Integration.Conditioning
open MeasureTheory TopologicalSpace NoAlarm RareBlocks
noncomputable section

abbrev Events := MeasureAlgebra cantorMeasure
abbrev m := MeasureAlgebra.law cantorMeasure

def reports : Presentation randomValuation m :=
  (MeasureAlgebra.borelPresentation cantorMeasure).random opens_isFitted

theorem old_iff {s : Set (ℕ → Bool)} (hs : MeasurableSet s) :
    MeasureAlgebra.classOf cantorMeasure s hs ∈ reports.marking ↔
      ∃ U : Opens (ℕ → Bool), (U : Set _) =ᵐ[cantorMeasure] s := by
  change _ ∈ ((MeasureAlgebra.borelPresentation cantorMeasure).random opens_isFitted).marking ↔ _
  rw [Presentation.random_marking]
  exact MeasureAlgebra.marked_iff _ _

def quietEvent : Events := (reports.map alarm)ᶜ

theorem quiet_unmarked : quietEvent ∉ reports.marking :=
  fun h => no_complement
    ((reports.complement_marked_iff randomValuation_faithful isCompl_compl).mp h)

/-- Open negation of the alarm is bottom, even after passage to Ran. -/
theorem open_negation :
    IsGreatest {B | B ∈ reports.marking ∧ B ⊓ reports.map alarm ≤ ⊥} ⊥ := by
  have a : IsGreatest {V : RandomOpens | V ⊓ alarm ≤ ⊥} ⊥ := by
    refine ⟨show (⊥ : RandomOpens) ⊓ alarm ≤ ⊥ from inf_le_left, fun V h => ?_⟩
    exact (dense_tail 2 V ((inf_comm _ _).trans (bot_unique h))).le
  simpa only [SigmaFrameHom.map_bot] using
    (reports.implication_iff randomValuation_faithful alarm ⊥ ⊥).mp a

theorem quiet_interior : reports.interior quietEvent = ⊥ :=
  (reports.interior_negation (U := alarm) isCompl_compl).unique open_negation

theorem quiet_image :
    (reports.refine random_fitted alarmPrice).map quiet = quietEvent := by
  have c := map_compl_pair (reports.refine random_fitted alarmPrice).map quiet_complement
  rw [Presentation.refine_base] at c
  exact c.right_unique isCompl_compl

theorem quiet_after_price :
    (reports.refine random_fitted alarmPrice).interior quietEvent = quietEvent :=
  (reports.refine random_fitted alarmPrice).interior_eq_iff.mpr ⟨quiet, quiet_image⟩

theorem quiet_mass : 1 / 2 ≤ (m quietEvent).toReal := by
  have e := quiet_value ⊤
  rw [SigmaFrameHom.map_top, inf_top_eq] at e
  rw [← quiet_image, Presentation.mass, e]
  exact half_le

theorem quiet_closed :
    ∃ s : Set (ℕ → Bool), ∃ hs : IsClosed s,
      MeasureAlgebra.classOf cantorMeasure s hs.measurableSet = quietEvent := by
  obtain ⟨s, hs⟩ : ∃ s, randomMap s = alarm := by
    generalize alarm = A
    induction A using SigmaSublocale.Quotient.inductionOn with
    | _ U => exact ⟨U, rfl⟩
  refine ⟨(s : Set _)ᶜ, s.isOpen.isClosed_compl, ?_⟩
  rw [quietEvent, ← hs]
  exact (MeasureAlgebra.compl_classOf cantorMeasure _ s.isOpen.measurableSet).symm

/-- Even the structure of a measured Boolean σ-frame cannot specify
the original opens intrinsically. Take two copies of the coin game. -/
theorem symmetry_moves_open :
    let d := MeasureAlgebra.Labels.twice cantorMeasure
    let P := (MeasureAlgebra.borelPresentation d).marking
    ∃ k : MeasureAlgebra d →σ MeasureAlgebra d, Function.Involutive k ∧
      (∀ A, MeasureAlgebra.law d (k A) = MeasureAlgebra.law d A) ∧ ¬ Set.MapsTo k P P := by
  obtain ⟨s, hs, eq⟩ := quiet_closed
  have bad : ¬ ∃ U : Opens (ℕ → Bool), (U : Set _) =ᵐ[cantorMeasure] s :=
    fun h => quiet_unmarked (eq ▸ (old_iff hs.measurableSet).mpr h)
  exact ⟨_, MeasureAlgebra.Labels.involutive _ hs.measurableSet,
    MeasureAlgebra.Labels.preserves _ hs.measurableSet,
    MeasureAlgebra.Labels.loses_open _ hs.measurableSet bad⟩

abbrev family (S : Set ℕ) := requests randomValuation localAlarm S

def selected (S : Set ℕ) : Presentation (law random_fitted (family S)) m :=
  reports.refine random_fitted (family S)

theorem marked_complement_iff (S : Set ℕ) (i : ℕ) :
    (reports.map (localAlarm i))ᶜ ∈ (selected S).marking ↔ i ∈ S := by
  have c : IsCompl ((selected S).map (base random_fitted (family S) (localAlarm i)))
      (reports.map (localAlarm i))ᶜ := by
    rw [selected, Presentation.refine_base]
    exact isCompl_compl
  exact ((selected S).complement_marked_iff (law_faithful _ _) c).trans (localAlarm_decided S i)

/-- This order comparison is inside a single classical measure algebra,
using the same classes for every original open. -/
theorem marking_order (S T : Set ℕ) :
    (selected S).marking ⊆ (selected T).marking ↔ S ⊆ T := by
  constructor
  · exact fun h i hi => (marked_complement_iff T i).mp (h ((marked_complement_iff S i).mpr hi))
  intro le
  let w := widen randomValuation random_fitted localAlarm le
  have eq : (selected T).map.comp w = (selected S).map := by
    apply (reports.extension random_fitted (family S)).unique
    · exact ⟨fun U => reports.refine_base random_fitted (family T) U,
        fun A => (selected T).mass (w A)⟩
    · exact ⟨reports.refine_base random_fitted (family S), (selected S).mass⟩
  rintro _ ⟨A, rfl⟩
  exact ⟨w A, DFunLike.congr_fun eq A⟩

theorem interior_order (S T : Set ℕ) :
    (selected S).interior ≤ (selected T).interior ↔ S ⊆ T :=
  ((selected S).marking_subset_iff (selected T)).symm.trans (marking_order S T)

def complete (S : Set ℕ) :
    Full (law random_fitted (family S)) (fitted random_fitted (family S)) ≃o Events :=
  (selected S).equiv _

@[simp] theorem complete_old (S : Set ℕ) (U : RandomOpens) :
    complete S (step _ _ (base random_fitted (family S) U)) = reports.map U :=
  ((selected S).comparison_step _ _).trans (reports.refine_base _ _ U)

end
end CantorSpace.EventLogic
