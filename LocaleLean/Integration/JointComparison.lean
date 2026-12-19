/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/

import LocaleLean.Integration.RandomProducts
import LocaleLean.Integration.JointCoins

/-! # Comparing joint randomness with the ordinary product measure

There are two maps on opens out of the tensor of the original coin
frames. One uses the ordinary square and the other the product of
the two random locales. Both become measured bijections after taking
the random quotient for the joint law.
-/

open SigmaCompleteLattice SigmaFrame SigmaFrame.Tensor SigmaValuation
open TopologicalSpace MeasureTheory
universe u

namespace SigmaFrame.Tensor
noncomputable section
variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
  [DecidableEq (Opens X)] [DecidableEq (Opens Y)]

/-- The two projections interpret tensor rectangles as ordinary rectangles. -/
def spatial : Opens X ⊗σ Opens Y →σ Opens (X × Y) :=
  lift (SigmaFrameHom.ofFrameHom (Opens.comap (ContinuousMap.fst : C(X × Y, X))))
    (SigmaFrameHom.ofFrameHom (Opens.comap (ContinuousMap.snd : C(X × Y, Y))))

theorem spatial_rect (U : Opens X) (V : Opens Y) :
    (spatial (tmul U V) : Set (X × Y)) = (U : Set X) ×ˢ (V : Set Y) := by
  rw [spatial, lift_tmul]
  rfl

variable [SecondCountableTopology X] [SecondCountableTopology Y]

/-- A countable subcover of the rectangles suffices. -/
theorem spatial_surjective : Function.Surjective (spatial (X := X) (Y := Y)) := by
  intro W
  have rect (p : W) : ∃ (U : Opens X) (V : Opens Y),
      (p : X × Y) ∈ spatial (tmul U V) ∧ spatial (tmul U V) ≤ W := by
    obtain ⟨s, t, hs, ht, x, y, le⟩ := isOpen_prod_iff.mp W.isOpen p.val.1 p.val.2 p.property
    refine ⟨⟨s, hs⟩, ⟨t, ht⟩, ?_⟩
    rw [spatial, lift_tmul]
    exact ⟨⟨x, y⟩, le⟩
  choose U V hit sub using rect
  let A (p : W) := tmul (U p) (V p)
  obtain ⟨S, count, e⟩ := isOpen_iUnion_countable
    (fun p => (spatial (A p) : Set (X × Y))) (fun p => (spatial (A p)).isOpen)
  let _ := count.toEncodable
  refine ⟨σiSup (fun i : S => A i), ?_⟩
  rw [SigmaFrameHom.map_σiSup]
  refine le_antisymm (σiSup_le _ _ fun i => sub i) ?_
  intro p h
  have hx : p ∈ ⋃ i ∈ S, (spatial (A i) : Set (X × Y)) := by
    rw [e]
    exact Set.mem_iUnion.mpr ⟨⟨p, h⟩, hit ⟨p, h⟩⟩
  obtain ⟨i, hi, hh⟩ := Set.mem_iUnion₂.mp hx
  exact le_σiSup (fun j : S => spatial (A j)) ⟨i, hi⟩ hh

variable [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]

omit [SecondCountableTopology X] in
theorem spatial_mass (μ : Measure X) (ν : Measure Y) [SFinite ν]
    (W : Opens X ⊗σ Opens Y) :
    ofMeasure (μ.prod ν) (spatial W) = ((ofMeasure μ).prod (ofMeasure ν)) W := by
  have e : (ofMeasure (μ.prod ν)).map spatial = (ofMeasure μ).prod (ofMeasure ν) := by
    apply SigmaValuation.tensor_ext
    intro U V
    rw [map_apply, prod_tmul]
    change (μ.prod ν) (spatial (tmul U V) : Set _) = μ U * ν V
    rw [spatial_rect, Measure.prod_prod]
  exact congrArg (fun ρ : SigmaValuation (Opens X ⊗σ Opens Y) => ρ W) e

end
end SigmaFrame.Tensor

namespace CantorSpace.Joint
open LocaleLean.Integration
noncomputable section
local instance : DecidableEq (Opens (ℕ → Bool)) := Classical.typeDecidableEq _

abbrev Raw := Opens (ℕ → Bool) ⊗σ Opens (ℕ → Bool)

abbrev rawLaw := cantorValuation.prod cantorValuation

abbrev spatialLaw := ofMeasure (cantorMeasure.prod cantorMeasure)

theorem raw_fitted : SigmaSublocale.IsFitted Raw :=
  Conditioning.fitted_of_clopens (ClopenGenerated.tensor cantor_clopen_cover cantor_clopen_cover)

theorem spatial_fitted : SigmaSublocale.IsFitted (Opens ((ℕ → Bool) × (ℕ → Bool))) :=
  RegularFitted.isFitted_opens

/-- From the raw tensor to the ordinary square, passing to joint randomness. -/
def toSpatial : (Random.ran rawLaw).Quotient →σ (Random.ran spatialLaw).Quotient :=
  Random.mapReports raw_fitted spatial_fitted spatial (spatial_mass cantorMeasure cantorMeasure)

theorem spatial_comparison : Function.Bijective toSpatial ∧
    ∀ U, Random.quotientValuation spatialLaw spatial_fitted (toSpatial U) =
      Random.quotientValuation rawLaw raw_fitted U :=
  ⟨Random.mapReports_bijective _ _ _ _ spatial_surjective, Random.mapReports_mass _ _ _ _⟩

/-- First pass to random streams separately, then jointly. -/
def toJoint : (Random.ran rawLaw).Quotient →σ (Random.ran independent).Quotient :=
  Random.mapReports raw_fitted fitted (onFactors randomMap randomMap)
    (onFactors_mass _ _ randomValuation_map randomValuation_map)

theorem joint_comparison : Function.Bijective toJoint ∧
    ∀ U, Random.quotientValuation independent fitted (toJoint U) =
      Random.quotientValuation rawLaw raw_fitted U := by
  have onto : Function.Surjective randomMap := by
    intro U
    induction U using SigmaSublocale.Quotient.inductionOn
    exact ⟨_, rfl⟩
  exact ⟨Random.mapReports_bijective _ _ _ _ (onFactors_surjective _ _ onto onto),
    Random.mapReports_mass _ _ _ _⟩

end
end CantorSpace.Joint
