/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.CongruenceTransport
import LocaleLean.Integration.LocalExtensions
import LocaleLean.Measure.LawTransport

/-! # The fibre of finite extensions is independent of the presentation

An arbitrary isomorphism of region lattices transports even the
non-cocontinuous extensions. Existence of a canonical extension for
every law, including infinite ones, is itself presentation invariant.
-/

open scoped ENNReal
open SigmaCompleteLattice
noncomputable section
namespace SigmaValuation
open SigmaSublocale (openSub closedSub)
variable {X Y : Type*} [SigmaFrame X] [SigmaFrame Y]
  (e : SigmaSublocale X ≃o SigmaSublocale Y)

namespace FiniteLaw
variable (μ : FiniteLaw Y)

theorem iso_price (A : SigmaSublocale X) :
    (transportIso e μ).price A = μ.price (e A) := μ.transport_price (Order.IsCoframeMap.of_iso e) A

theorem extension_reindex {ρ : SigmaValuation (SigmaSublocale Y)} (k : ρ.onOpens = μ.val) :
    (ρ.reindex e).onOpens = (transportIso e μ).val := by
  apply SigmaValuation.ext
  intro u
  have h := Order.IsCoframeMap.of_iso e
  have a := h.isCompl (openSub_isCompl_closedSub u)
  exact (agree_compl k a).trans (μ.transport_apply h u).symm

def extensionEquiv : Extensions μ.val ≃ Extensions (transportIso e μ).val where
  toFun ρ := ⟨ρ.val.reindex e,μ.extension_reindex e ρ.property⟩
  invFun τ := ⟨τ.val.reindex e.symm,by
    have t := extension_reindex e.symm _ τ.property
    have i : transportIso e.symm (transportIso e μ) = μ := (transportIso e).symm_apply_apply _
    rwa [i] at t⟩
  left_inv ρ := Subtype.ext (SigmaValuation.ext fun A => congrArg ρ.val (e.apply_symm_apply A))
  right_inv τ := Subtype.ext (SigmaValuation.ext fun A => congrArg τ.val (e.symm_apply_apply A))

theorem transport_boolean (k : μ.BooleanContinuity) : (transportIso e μ).BooleanContinuity :=
  (boolean_iff_valuation _).mpr ⟨k.extension.reindex e,fun A => (μ.iso_price e A).symm⟩

theorem transport_boolean_iff : (transportIso e μ).BooleanContinuity ↔ μ.BooleanContinuity := by
  refine ⟨fun k => ?_,μ.transport_boolean e⟩
  have i : transportIso e.symm (transportIso e μ) = μ := (transportIso e).symm_apply_apply _
  simpa only [i] using transport_boolean e.symm _ k

end FiniteLaw

/-- All finite observable laws admit a cocontinuous region valuation. -/
def UniversalExtension (X : Type*) [SigmaFrame X] :=
  ∀ μ : FiniteLaw X, μ.BooleanContinuity

namespace UniversalExtension
variable (k : UniversalExtension X)
include k

theorem local_tests (μ : SigmaValuation X) : μ.LocalImplications :=
  fun _ _ => (FiniteLaw.boolean_iff_implications _).mp (k _)

theorem greatest (μ : SigmaValuation X) :
    ∃ ρ : Extensions μ, ρ.val.IsCocontinuousOnFinite ∧ ∀ τ : Extensions μ, ∀ A, τ.val A ≤ ρ.val A :=
  (local_iff_greatest μ).mp (k.local_tests μ)

theorem unique_canonical (μ : SigmaValuation X) [μ.IsSigmaFiniteValuation] :
    ∃! ρ : SigmaValuation (SigmaSublocale X), ρ.onOpens = μ ∧ ρ.IsCocontinuousOnFinite :=
  (local_iff_unique μ).mp (k.local_tests μ)

include e in
theorem along : UniversalExtension Y :=
  fun μ => (μ.transport_boolean_iff e).mp (k _)

omit k

theorem iff_all : UniversalExtension X ↔ ∀ μ : SigmaValuation X, μ.HasCanonicalExtension := by
  refine ⟨fun a μ => (local_iff_exists μ).mp (a.local_tests μ),fun t μ => ?_⟩
  obtain ⟨ρ,b,c⟩ := t μ.val
  have := FiniteLaw.finite_of_agree b
  have q : ρ.IsCocontinuous := by
    rintro S d ⟨x,m⟩
    exact c S d ⟨x,m⟩ ⟨x,m,ρ.measure_lt_top x⟩
  exact (FiniteLaw.boolean_iff_valuation μ).mpr ⟨ρ,(FiniteLaw.cocontinuous_iff b).mp q⟩

include e in
theorem iff_iso : UniversalExtension X ↔ UniversalExtension Y :=
  ⟨fun a => a.along e,fun a => a.along e.symm⟩

theorem fitted (fit : SigmaSublocale.IsFitted X) : UniversalExtension X :=
  fun μ => (FiniteLaw.boolean_iff_valuation μ).mpr
    ⟨μ.val.outerSubValuation fit,μ.ordinary_iff.mpr (μ.val.approximate_of_fitted fit)⟩

include e in
theorem of_fitted_presentation (fit : SigmaSublocale.IsFitted Y) : UniversalExtension X :=
  (iff_iso e).mpr (fitted fit)

end UniversalExtension
end SigmaValuation
end
