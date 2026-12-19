/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/

import LocaleLean.Integration.ContinuousVersion
import LocaleLean.Integration.L1Random
import LocaleLean.Integration.Observation

/-! # Transporting L¹ through measured observations

The pullback to a faithful measured refinement is a continuous
linear contraction. In particular refined open tests can be applied
to an L¹ limit of old tables.
-/

open scoped LocaleIntegral ENNReal
namespace LocaleLean.Integration.Conditioning
open SigmaValuation SignedLayer
open SigmaSublocale (IsFitted)
noncomputable section
universe u
variable {X Y : Type u} [SigmaFrame X] [SigmaFrame Y] {μ : SigmaValuation X}
  {ν : SigmaValuation Y} (fit : IsFitted X)
  (faith : Random.IsFaithful ν) (b : X →σ Y) (hm : ∀ U, ν (b U) = μ U)

section
variable (compatible : ∀ {p q : IntegrablePair μ}, mk p = mk q →
  mk (p.pullback b hm) = mk (q.pullback b hm))

private def move : L¹ₗ μ → L¹ₗ ν :=
  Quotient.lift (fun p : IntegrablePair μ => mk (p.pullback b hm))
    (fun _ _ e => compatible (Quotient.sound e))

private def moving : L¹ₗ μ →+ L¹ₗ ν :=
  AddMonoidHom.mk' (move b hm compatible) (by
    intro x y
    induction x using Quotient.inductionOn with
    | _ p =>
      induction y using Quotient.inductionOn with
      | _ q =>
        change mk ((p.add q).pullback b hm) = mk ((p.pullback b hm).add (q.pullback b hm))
        apply congrArg mk
        apply IntegrablePair.ext <;>
          simp [IntegrablePair.pullback, IntegrablePair.add])

private theorem variation_move (x : L¹ₗ μ) :
    (moving b hm compatible x).variation ≤ x.variation := by
  apply le_iInf₂
  intro p hp
  rw [← hp, ← p.cost_pullback b hm]
  exact variation_le _ rfl

/-- Pullback whenever equivalent representatives remain equivalent. -/
def transportOfCompatible : L¹ₗ μ →L[ℝ] L¹ₗ ν :=
  (moving b hm compatible).toRealLinearMap (AddMonoidHomClass.continuous_of_bound _ 1 fun x => by
    rw [one_mul, norm_eq, norm_eq]
    exact ENNReal.toReal_mono x.variation_ne_top (variation_move b hm compatible x))

theorem norm_transportOfCompatible_le (x : L¹ₗ μ) :
    ‖transportOfCompatible b hm compatible x‖ ≤ ‖x‖ :=
  ENNReal.toReal_mono x.variation_ne_top (variation_move b hm compatible x)

end

variable [IsFiniteValuation μ]

def transport : L¹ₗ μ →L[ℝ] L¹ₗ ν :=
  transportOfCompatible b hm (pullback_mk_eq fit faith b hm)

theorem transport_mk (p : IntegrablePair μ) :
    transport fit faith b hm (mk p) = mk (p.pullback b hm) := rfl

theorem transport_event [IsFiniteValuation ν] (U : X) :
    transport fit faith b hm (event μ U) = event ν (b U) := by
  unfold event
  rw [transport_mk]
  apply congrArg mk
  apply IntegrablePair.ext <;> simp [IntegrablePair.pullback]

theorem transport_table [IsFiniteValuation ν] (P : Observation μ) (a : P.Index → ℝ) (V : Y) :
    (transport fit faith b hm (P.table a)).integralOn V =
      ∑ i, a i * (ν (b (P.cell i) ⊓ V)).toReal := by
  rw [← integralOnL_apply, Observation.table, map_sum, map_sum]
  simp only [map_smul, transport_event, integralOnL_apply, integralOn_event, smul_eq_mul]

variable {b hm}
theorem Version.transport_represents {x : L¹ₗ μ} {F : Reals.C Y} (v : Version b hm x F) :
    (transport fit faith b hm x).Represents F := by
  obtain ⟨p, rfl, h⟩ := v
  exact h

end
end LocaleLean.Integration.Conditioning
