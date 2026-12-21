/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.StreamFaithful
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-! # Which changes of prior break a symmetry?

Assuming the base law is preserved, a second dominated law is preserved
exactly when its likelihood ratio is fixed almost surely. This criterion
applies to automorphisms of the region order, even when they move opens.
-/

namespace MeasureTheory.MeasurePreserving
open Filter
open scoped ENNReal

variable {α : Type*} [MeasurableSpace α] {ρ : Measure α} {f g : α → α}

theorem map_density (h : MeasurePreserving f ρ ρ) {w : α → ℝ≥0∞} (hw : Measurable w) :
    (ρ.withDensity (w ∘ f)).map f = ρ.withDensity w := by
  ext1 A ha
  rw [Measure.map_apply h.measurable ha,withDensity_apply _ (h.measurable ha),
    withDensity_apply _ ha]
  have eq := setLIntegral_map (μ := ρ) ha hw h.measurable
  rw [h.map_eq] at eq
  exact eq.symm

theorem fixes_density_iff [SigmaFinite ρ] (h : MeasurePreserving f ρ ρ)
    (mg : Measurable g) (inv : g ∘ f =ᵐ[ρ] id) {w : α → ℝ≥0∞} (hw : Measurable w) :
    MeasurePreserving f (ρ.withDensity w) (ρ.withDensity w) ↔ w ∘ f =ᵐ[ρ] w := by
  rw [← withDensity_eq_iff_of_sigmaFinite (hw.comp h.measurable).aemeasurable hw.aemeasurable]
  have cancel (u : α → ℝ≥0∞) :
      ((ρ.withDensity u).map f).map g = ρ.withDensity u := by
    rw [Measure.map_map mg h.measurable,
      Measure.map_congr ((withDensity_absolutelyContinuous ρ u).ae_eq inv),Measure.map_id]
  constructor
  · intro k
    have t := congrArg (Measure.map g) ((h.map_density hw).trans k.map_eq.symm)
    rwa [cancel,cancel] at t
  intro eq
  have t := h.map_density hw
  rw [eq] at t
  exact ⟨h.measurable,t⟩

end MeasureTheory.MeasurePreserving

namespace CantorSpace.ClosedNull
open TopologicalSpace MeasureTheory Filter NoAlarm NullPieces SigmaSublocale
noncomputable section
local notation "Ω" => ℕ → Bool
local notation "V" => Opens Ω
local notation "X" => RandomOpens
local notation "L" => SigmaSublocale RandomOpens
local notation "m" => cantorMeasure
local notation "μ" => randomValuation

open LocaleLean.Integration SigmaValuation
open scoped ENNReal

/-- The entire outer price function is invariant. -/
def Keeps (ν : SigmaValuation X) (e : L ≃o L) : Prop :=
  ∀ A, ν.outerSub (e A) = ν.outerSub A

variable {ν η : SigmaValuation X} {ρ τ : Measure Ω}
  {f : Ω → Ω} {e : L ≃o L} [IsFiniteValuation ν] [IsFiniteValuation η]

theorem Keeps.density_iff (base : Keeps ν e) (h : Matches ν ρ) (k : Matches η τ)
    (r : Represents f e) (mf : Measurable f) {w : Ω → ℝ≥0∞}
    (hw : Measurable w) (law : ρ.withDensity w = τ) :
    Keeps η e ↔ w ∘ f =ᵐ[ρ] w := by
  let _ := h.finite
  obtain ⟨g,mg,u⟩ := exists_borel e.symm
  have inv := (r.inverse u).filter_mono (h.ac.ae_le.trans ae_le_large)
  have mp := (h.transport_iff h r mf).mp base
  rw [Keeps,k.transport_iff k r mf,← law,mp.fixes_density_iff mg inv hw]

theorem Keeps.ratio_iff (base : Keeps ν e) (dom : Random.ran η ≤ Random.ran ν)
    (r : Represents f e) (mf : Measurable f) :
    Keeps η e ↔ (ordinary η).rnDeriv (ordinary ν) ∘ f =ᵐ[ordinary ν]
      (ordinary η).rnDeriv (ordinary ν) :=
  base.density_iff (matches_ordinary ν) (matches_ordinary η) r mf (Measure.measurable_rnDeriv _ _)
    (Measure.withDensity_rnDeriv_eq _ _
      (((matches_ordinary η).ran_le_iff (matches_ordinary ν)).mp dom))

/-- A separating likelihood ratio leaves no symmetry at all. -/
theorem rigid_pair (h : Matches ν ρ) (k : Matches η τ) (faith : Random.IsFaithful ν)
    {w : Ω → ℝ≥0∞} (hw : Measurable w) (inj : Function.Injective w)
    (law : ρ.withDensity w = τ) (base : Keeps ν e) (tilt : Keeps η e) :
    e = OrderIso.refl _ := by
  obtain ⟨f,mf,r⟩ := exists_borel e
  have eq := (base.density_iff h k r mf hw law).mp tilt
  exact r.id_iff.mpr (((h.faithful_iff.mp faith).ae_eq eq).mono fun _ hx => inj hx)

end
end CantorSpace.ClosedNull
