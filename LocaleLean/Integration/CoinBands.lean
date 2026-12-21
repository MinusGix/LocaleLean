/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.BandPresentation
import LocaleLean.Integration.MeasureAlgebraComparison
import LocaleLean.Integration.NoAlarmConditioning

/-! # Fair mixtures, regular regions and the ordinary measure algebra

The three descriptions of events are order isomorphic. The identification
sends original opens to their ordinary classes and recovers all their
numbers from the midpoint operation and a marked fair law.
-/

open scoped ENNReal
open SigmaValuation SigmaCompleteLattice NullMixtures
namespace CantorSpace.ProbabilityAlgebra
open LocaleLean.Integration NoAlarm FiniteLaw
open SigmaSublocale (openSub closedSub)
noncomputable section
local notation "X" => RandomOpens
local notation "L" => SigmaSublocale X
local notation "B" => FiniteLaw.Band X
local notation "D" => ProbabilityLaw X
local notation "M" => MeasureAlgebra cantorMeasure

def fair : D := ⟨randomValuation,inferInstance⟩

theorem strict : Random.IsFaithful fair.val := randomValuation_faithful

theorem universal : UniversalExtension X := UniversalExtension.fitted random_fitted

theorem control : fair.finite.Controls := Band.controls_of_universal universal strict

def fromFull : Conditioning.Full fair.finite.val random_fitted ≃o M :=
  MeasureAlgebra.fromRandom cantorMeasure opens_isFitted

def borel : B ≃o M := (Band.fullBands random_fitted control).symm.trans fromFull

theorem borel_fair (U : B) : MeasureAlgebra.law cantorMeasure (borel U) = fair.onBands U := by
  obtain ⟨A,rfl⟩ := (Band.fullBands random_fitted control).surjective U
  rw [borel,OrderIso.trans_apply,OrderIso.symm_apply_apply,
    ProbabilityLaw.onBands_apply,Band.fullBands_mass]
  exact ((MeasureAlgebra.borelPresentation cantorMeasure).random opens_isFitted).comparison_mass _ A

theorem borel_open (U : TopologicalSpace.Opens (ℕ → Bool)) :
    borel (Band.observations X (randomMap U)) =
      MeasureAlgebra.classOf cantorMeasure U U.isOpen.measurableSet := by
  rw [← Band.fullBands_step random_fitted control,borel,OrderIso.trans_apply,
    OrderIso.symm_apply_apply]
  exact MeasureAlgebra.fromRandom_open cantorMeasure opens_isFitted U

def regular : Band.RegularRegion X ≃o M :=
  (Band.regularBands (μ := fair.finite) strict universal).trans borel

def events : Faces (@ProbabilityLaw.mix X _) ≃o M :=
  (ProbabilityLaw.faceIso X).symm.trans borel

theorem events_face (U : B) : events (ProbabilityLaw.face U) = borel U :=
  congrArg borel ((ProbabilityLaw.faceIso X).symm_apply_apply U)

theorem events_mass (W : Faces (@ProbabilityLaw.mix X _)) :
    (MeasureAlgebra.law cantorMeasure (events W)).toReal =
      mass ProbabilityLaw.mix W.val fair := by
  obtain ⟨U,rfl⟩ := (ProbabilityLaw.faceIso X).surjective W
  change (MeasureAlgebra.law cantorMeasure (events (ProbabilityLaw.face U))).toReal =
    mass ProbabilityLaw.mix (ProbabilityLaw.face U).val fair
  rw [events_face,borel_fair,ProbabilityLaw.mass_band]

def eventOf (A : L) : M := borel (Band.ofRegion A)

theorem event_le {A C : L} : eventOf A ≤ eventOf C ↔ ￢￢A ≤ ￢￢C :=
  borel.le_iff_le.trans (Band.region_le_iff (μ := fair.finite) strict universal)

theorem event_eq {A C : L} : eventOf A = eventOf C ↔ ￢￢A = ￢￢C :=
  borel.injective.eq_iff.trans (Band.region_eq_iff (μ := fair.finite) strict universal)

theorem event_price (A : L) :
    MeasureAlgebra.law cantorMeasure (eventOf A) = randomValuation.outerSub A := by
  rw [eventOf,borel_fair,ProbabilityLaw.onBands_apply,Band.region_price]
  exact (fair.finite.ordinary_iff.mpr (randomValuation.approximate_of_fitted random_fitted) _).symm

theorem event_surjective : Function.Surjective eventOf := by
  intro a
  obtain ⟨A,rfl⟩ := regular.surjective a
  exact ⟨A.val,rfl⟩

end
end CantorSpace.ProbabilityAlgebra
