/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.Joinings
import LocaleLean.Measure.ValuationMeasure
import LocaleLean.Measure.ZeroOne
import Mathlib.Dynamics.Ergodic.Extreme
import Mathlib.Topology.Metrizable.Urysohn

/-! # Ergodic systems are uniquely ergodic on their random space

A measure-preserving map of a second countable regular space is ergodic for a finite measure
exactly when the measure is the only invariant valuation of its mass that lies in the random
part (`ergodic_iff_onlyLaw`). In terms of the random space alone: it has only one invariant
law of that mass (`onlyLaw_iff_random`).
-/

open TopologicalSpace MeasureTheory SigmaValuation SigmaSublocale
open scoped ENNReal

namespace Joinings

/-- The condition on laws can be read on the random space. -/
theorem onlyLaw_iff_random {X : Type*} [SigmaFrame X] {μ : SigmaValuation X}
    [IsFiniteValuation μ] (fit : IsFitted X) {f : X →σ X} (pres : ∀ u, μ (f u) = μ u) :
    OnlyLaw μ f ↔ ∀ σ : SigmaValuation (Random.ran μ).Quotient, σ ⊤ = μ ⊤ →
      (∀ w, σ (Random.mapReports fit fit f pres w) = σ w) → σ = Random.quotientValuation μ fit := by
  constructor
  · intro only σ top inv
    let l := σ.map (SigmaSublocale.Quotient.mkHom (Random.ran μ))
    have k := only l top (ran_le_of_random fit l top σ fun _ => rfl)
      fun u => inv (SigmaSublocale.Quotient.mk _ u)
    exact map_injective (mkHom_surjective _) fun u => congrArg (fun ρ : SigmaValuation X => ρ u) k
  · intro uniq l top le inv
    have : IsFiniteValuation l := ⟨top.trans_ne (μ.measure_ne_top _)⟩
    have good (a b : X) (h : (Random.ran μ).rel a b) : l a = l b :=
      Random.measure_eq_of_ran_rel l fit (le _ _ h)
    have k := uniq (l.descend (Random.ran μ) good) top fun w => by
      induction w using SigmaSublocale.Quotient.inductionOn
      exact inv _
    exact SigmaValuation.ext fun u => congrArg
      (fun ρ : SigmaValuation (Random.ran μ).Quotient => ρ (SigmaSublocale.Quotient.mk _ u)) k

variable {X : Type*} [TopologicalSpace X] [SecondCountableTopology X] [RegularSpace X]
  [MeasurableSpace X] [BorelSpace X] {m : Measure X} [IsFiniteMeasure m]

variable (m) in
/-- Every finite Borel measure on a second countable regular space is outer regular. -/
instance (priority := 50) outerRegular : m.OuterRegular := by
  have : m.WeaklyRegular := inferInstance
  infer_instance

/-- A law inside the random part of `m` is a measure with fewer sets of positive measure. -/
theorem exists_absolutelyContinuous {l : SigmaValuation (Opens X)} (top : l ⊤ = ofMeasure m ⊤)
    (le : Random.ran l ≤ Random.ran (ofMeasure m)) :
    ∃ k : Measure X, IsFiniteMeasure k ∧ ofMeasure k = l ∧ k ≪ m := by
  obtain ⟨k, rfl⟩ := exists_measure l
  have fin : IsFiniteMeasure k := ⟨lt_top_iff_ne_top.mpr
    (top.trans_ne ((ofMeasure m).measure_ne_top _))⟩
  refine ⟨k, fin, rfl, fun N hN => ?_⟩
  rw [← SigmaValuation.outerSub_ofSet] at hN ⊢
  exact (Random.ran_le_iff_null (ofMeasure m) RegularFitted.isFitted_opens (ofMeasure k)).mp le _ hN

omit [SecondCountableTopology X] [RegularSpace X] in
/-- A valuation on opens is invariant exactly when the measure is. -/
theorem measurePreserving_iff {f : C(X, X)} :
    MeasurePreserving f m m ↔ ∀ U, ofMeasure m (comapHom f U) = ofMeasure m U := by
  constructor
  · intro h U
    exact h.measure_preimage U.isOpen.measurableSet.nullMeasurableSet
  · intro h
    refine ⟨f.continuous.measurable, ?_⟩
    have := Measure.isFiniteMeasure_map m f
    refine measure_ext_opens (SigmaValuation.ext fun U => ?_)
    exact (Measure.map_apply f.continuous.measurable U.isOpen.measurableSet).trans (h U)

/-- **Ergodicity is uniqueness of the invariant law on the random space.** -/
theorem ergodic_iff_onlyLaw {f : C(X, X)} (pres : MeasurePreserving f m m) :
    Ergodic f m ↔ OnlyLaw (ofMeasure m) (comapHom f) := by
  have fit : IsFitted (Opens X) := RegularFitted.isFitted_opens
  constructor
  · intro erg l top le inv
    obtain ⟨k, fin, rfl, ac⟩ := exists_absolutelyContinuous top le
    rw [erg.eq_of_absolutelyContinuous_measure_univ_eq (measurePreserving_iff.mpr inv) ac top]
  · intro only
    refine (SigmaValuation.ergodic_iff m fit pres).mpr fun Z inv => ?_
    rw [aeSub_eq_ran m fit]
    exact zero_one_of_unique (a := fun _ : Unit => comapHom f) fit
      (fun _ => measurePreserving_iff.mp pres) (fun l top le h => only l top le (h ()))
      fun _ => inv

end Joinings
