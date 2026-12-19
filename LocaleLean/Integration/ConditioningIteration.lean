/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.ConditioningNormalForm

/-! # One full round of continuous conditioning suffices

Full refinement requests all old event indicators. Every fitted finite
base reaches a faithful Boolean σ-frame. Any subsequent family of price
tests has an invertible base map, even without a generating filtration.
-/

open scoped LocaleIntegral
namespace LocaleLean.Integration.Conditioning
open SigmaValuation SigmaCompleteLattice
open SigmaSublocale (IsFitted)
noncomputable section
universe u v w
variable {X Y : Type u} [SigmaFrame X] [SigmaFrame Y]
  {μ : SigmaValuation X} [IsFiniteValuation μ]
  {ι : Type v} {κ : Type w} (fit : IsFitted X) (s : ι → L¹ₗ μ)

/-- On a faithful Boolean base the canonical map itself has a measured
inverse, for any choice of prices. -/
theorem inverse_of_boolean (hμ : Random.IsFaithful μ) (hc : ComplementedLattice X) :
    ∃ k : Space fit s →σ X, k.comp (base fit s) = SigmaFrameHom.id ∧
      (base fit s).comp k = SigmaFrameHom.id ∧ ∀ A, μ (k A) = law fit s A := by
  have hm (U : X) : μ (SigmaFrameHom.id U) = μ U := rfl
  choose F hf using fun i =>
    exists_of_complements SigmaFrameHom.id hm hc.exists_isCompl hμ (s i)
  obtain ⟨k, ⟨kb, km⟩, _⟩ := factors fit s fit hμ SigmaFrameHom.id hm F hf
  refine ⟨k, DFunLike.ext _ _ kb, ?_, km⟩
  apply (factors fit s (fitted fit s) (law_faithful fit s) _ (law_base fit s)
    (readout fit s) (readout_version fit s)).unique
  · exact ⟨fun U => congrArg (base fit s) (kb U), fun A => (law_base fit s _).trans (km A)⟩
  · exact ⟨fun _ => rfl, fun _ => rfl⟩

theorem bijective_of_boolean (hμ : Random.IsFaithful μ) (hc : ComplementedLattice X) :
    Function.Bijective (base fit s) := by
  obtain ⟨k, _, e, _⟩ := inverse_of_boolean fit s hμ hc
  exact ⟨base_injective fit s hμ, fun A => ⟨k A, DFunLike.congr_fun e A⟩⟩

/-- A price family that decides every old report is already a fixed
point for every further family, including prices on the new space. -/
theorem stable_after_deciding (dec : ∀ U, IsComplemented (base fit s U))
    (t : κ → L¹ₗ (law fit s)) : Function.Bijective (base (fitted fit s) t) :=
  bijective_of_boolean _ _ (law_faithful fit s) (space_boolean fit s dec)

variable (μ) in
abbrev Full := Space fit (SignedLayer.event μ)

variable (μ) in
abbrev step : X →σ Full μ fit := base fit (SignedLayer.event μ)

variable (μ) in
abbrev fullLaw : SigmaValuation (Full μ fit) := law fit (SignedLayer.event μ)

variable (μ) in
theorem full_fitted : IsFitted (Full μ fit) := fitted fit _

variable (μ) in
theorem step_decides (U : X) : IsComplemented (step μ fit U) :=
  ⟨_, event_complement fit (full_fitted μ fit) (law_faithful fit _) _ _ U
    (readout_version fit (SignedLayer.event μ) U)⟩

variable (μ) in
theorem full_boolean : ComplementedLattice (Full μ fit) :=
  space_boolean fit (SignedLayer.event μ) (step_decides μ fit)

variable (μ) in
theorem full_eq_hull : Function.Bijective (incl fit (SignedLayer.event μ)) :=
  (incl_bijective_iff fit _).mpr (step_decides μ fit)

/-- A fixed point needs both Boolean logic and separation by the measure.
The first step may identify tests of an unfaithful valuation. -/
theorem step_bijective_iff :
    Function.Bijective (step μ fit) ↔ Random.IsFaithful μ ∧ ComplementedLattice X := by
  constructor
  · rintro ⟨inj, surj⟩
    constructor
    · intro U V le e
      apply inj
      apply law_faithful fit (SignedLayer.event μ) _ _ ((step μ fit).monotone le)
      exact (law_base fit _ U).trans (e.trans (law_base fit _ V).symm)
    constructor
    intro U
    obtain ⟨V, h⟩ := step_decides μ fit U
    obtain ⟨W, rfl⟩ := surj V
    refine ⟨W, disjoint_iff.mpr (inj ?_), codisjoint_iff.mpr (inj ?_)⟩
    · rw [map_inf, SigmaFrameHom.map_bot, h.inf_eq_bot]
    · rw [SigmaFrameHom.map_sup, SigmaFrameHom.map_top, h.sup_eq_top]
  · exact fun ⟨hμ, hc⟩ => bijective_of_boolean fit _ hμ hc

variable (μ) in
/-- The second canonical step is an isomorphism over the first. -/
theorem idempotent :
    Function.Bijective (step (fullLaw μ fit) (full_fitted μ fit)) :=
  (step_bijective_iff _).mpr ⟨law_faithful fit _, full_boolean μ fit⟩

variable (μ) in
theorem second_inverse :
    ∃ k : Full (fullLaw μ fit) (full_fitted μ fit) →σ Full μ fit,
      k.comp (step (fullLaw μ fit) (full_fitted μ fit)) = SigmaFrameHom.id ∧
      (step (fullLaw μ fit) (full_fitted μ fit)).comp k = SigmaFrameHom.id ∧
      ∀ A, fullLaw μ fit (k A) = fullLaw (fullLaw μ fit) (full_fitted μ fit) A :=
  inverse_of_boolean _ _ (law_faithful fit _) (full_boolean μ fit)

namespace Experiment
variable {τ : SigmaValuation Y} (D : Experiment μ τ)

theorem reports_boolean : ComplementedLattice (D.Reports fit) :=
  space_boolean fit D.density fun U => ⟨_, D.decides fit U⟩

theorem reports_eq_hull : Function.Bijective (incl fit D.density) :=
  (incl_bijective_iff fit _).mpr fun U => ⟨_, D.decides fit U⟩

theorem stable (t : ι → L¹ₗ (law fit D.density)) :
    Function.Bijective (base (fitted fit D.density) t) :=
  stable_after_deciding fit _ (fun U => ⟨_, D.decides fit U⟩) t

end Experiment
end
end LocaleLean.Integration.Conditioning
