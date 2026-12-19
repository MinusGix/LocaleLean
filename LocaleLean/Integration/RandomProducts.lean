/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/

import LocaleLean.Integration.ProductSupport
import LocaleLean.Measure.RandomQuotient

/-! # Taking the random quotient before and after a product

For finite laws on fitted σ-frames, a surjective homomorphism preserving
all open prices induces a measured isomorphism after taking Ran. Apply
this to products of quotient maps. This compares the result of taking
Ran once at the end with taking it both coordinatewise and at the end.
-/

open SigmaCompleteLattice SigmaFrame SigmaFrame.Tensor SigmaValuation
open SigmaSublocale (IsFitted)
universe u

namespace Random
noncomputable section
variable {X Y : Type u} [SigmaFrame X] [SigmaFrame Y]
  {μ : SigmaValuation X} {ν : SigmaValuation Y}
  [IsFiniteValuation μ] [IsFiniteValuation ν] (fx : IsFitted X) (fy : IsFitted Y)
  (b : X →σ Y) (mass : ∀ U, ν (b U) = μ U)

include fx fy mass in
theorem report_rel_iff (U V : X) :
    (ran μ).rel U V ↔ (ran ν).rel (b U) (b V) := by
  rw [ran_rel_iff μ fx, ran_rel_iff ν fy, ← b.map_inf, mass, mass, mass]

/-- The homomorphism induced by a measure-preserving map on random opens. -/
def mapReports : (ran μ).Quotient →σ (ran ν).Quotient :=
  SigmaSublocale.Quotient.descend ((SigmaSublocale.Quotient.mkHom (ran ν)).comp b)
    fun h => SigmaSublocale.Quotient.mk_eq_mk.mpr ((report_rel_iff fx fy b mass _ _).mp h)

theorem mapReports_mass (A : (ran μ).Quotient) :
    quotientValuation ν fy (mapReports fx fy b mass A) = quotientValuation μ fx A := by
  induction A using SigmaSublocale.Quotient.inductionOn
  exact mass _

theorem mapReports_injective : Function.Injective (mapReports fx fy b mass) := by
  intro U V
  induction U using SigmaSublocale.Quotient.inductionOn
  induction V using SigmaSublocale.Quotient.inductionOn
  intro h
  exact SigmaSublocale.Quotient.mk_eq_mk.mpr
    ((report_rel_iff fx fy b mass _ _).mpr (SigmaSublocale.Quotient.mk_eq_mk.mp h))

theorem mapReports_bijective (onto : Function.Surjective b) :
    Function.Bijective (mapReports fx fy b mass) := by
  refine ⟨mapReports_injective fx fy b mass, fun A => ?_⟩
  induction A using SigmaSublocale.Quotient.inductionOn
  rename_i V
  obtain ⟨U, rfl⟩ := onto V
  exact ⟨SigmaSublocale.Quotient.mk (ran μ) U, rfl⟩

end
end Random

namespace SigmaFrame.Tensor
noncomputable section
variable {X Y X' Y' : Type u} [SigmaFrame X] [SigmaFrame Y] [SigmaFrame X'] [SigmaFrame Y']
  [DecidableEq X] [DecidableEq Y] [DecidableEq X'] [DecidableEq Y']
  (a : X →σ X') (b : Y →σ Y')

/-- Take inverse images separately on the two factors. -/
def onFactors : X ⊗σ Y →σ X' ⊗σ Y' := lift (inl.comp a) (inr.comp b)

theorem onFactors_rect (U : X) (V : Y) :
    onFactors a b (tmul U V) = tmul (a U) (b V) := lift_tmul _ _ _ _

theorem onFactors_surjective (ha : Function.Surjective a) (hb : Function.Surjective b) :
    Function.Surjective (onFactors a b) := by
  intro W
  obtain ⟨U, V, rfl⟩ := exists_rectangles W
  choose u hu using fun n => ha (U n)
  choose v hv using fun n => hb (V n)
  refine ⟨σSup fun n => tmul (u n) (v n), ?_⟩
  rw [SigmaFrameHom.map_σSup]
  exact congrArg σSup (funext fun n => by rw [onFactors_rect, hu, hv])

theorem onFactors_mass {μ : SigmaValuation X} {ν : SigmaValuation Y}
    {μ' : SigmaValuation X'} {ν' : SigmaValuation Y'}
    (ha : ∀ U, μ' (a U) = μ U) (hb : ∀ V, ν' (b V) = ν V) (W : X ⊗σ Y) :
    (μ'.prod ν') (onFactors a b W) = (μ.prod ν) W := by
  have eq : (μ'.prod ν').map (onFactors a b) = μ.prod ν := by
    apply SigmaValuation.tensor_ext
    intro U V
    rw [map_apply, onFactors_rect, prod_tmul, prod_tmul, ha, hb]
  exact congrArg (fun ρ : SigmaValuation (X ⊗σ Y) => ρ W) eq

end
end SigmaFrame.Tensor
