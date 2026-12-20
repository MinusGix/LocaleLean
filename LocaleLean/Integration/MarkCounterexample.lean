/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.CrowdedLogic
import LocaleLean.Integration.FullMarks
import LocaleLean.Integration.BandPresentation

/-! # Marked probabilities need not determine the region lattice

Two clopen-generated regular logics have isomorphic Boolean orders of
complemented regions, with corresponding prices for every probability.
A midpoint bijection and its inverse pass all the marked face tests.
The map from the crowded to the discrete laws has no coframe lift.
-/

open scoped ENNReal
open SigmaValuation SigmaCompleteLattice NullMixtures
noncomputable section

open LocaleLean.Integration Order SigmaSublocale
namespace ProbabilityLaw
open FiniteLaw
variable {X Y : Type*} [SigmaFrame X] [SigmaFrame Y]
  {p : ProbabilityLaw X} {ν : FiniteLaw Y}

theorem action_faithful (u : UniversalExtension X)
    (g : Random.IsFaithful ν.val) (e : Band Y ≃o Band X) (f : Random.IsFaithful p.val) :
    Random.IsFaithful (bandAction e p).val := by
  have a : Random.IsFaithful p.onBands.val :=
    Band.band_faithful.mpr (Band.controls_of_universal (μ := p.finite) u f)
  intro y z h k
  apply g _ _ h
  rw [← Band.observation_price ν,← Band.observation_price ν]
  apply congrArg ν.bandLaw.val
  apply e.injective
  apply a _ _ (e.monotone ((Band.observations Y).monotone h))
  rw [← bandAction_price,← bandAction_price,onBands_observation,onBands_observation]
  exact k

/-- These data include all scores on all complemented regions. -/
structure SameData (E : ProbabilityLaw X ≃ ProbabilityLaw Y)
    (j : Clopen (SigmaSublocale Y) ≃o Clopen (SigmaSublocale X)) : Prop where
  forward : PullsFaces mix mix (markedFaces X) (markedFaces Y) E
  backward : PullsFaces mix mix (markedFaces Y) (markedFaces X) E.symm
  strict : ∀ p, Random.IsFaithful p.val ↔ Random.IsFaithful (E p).val
  prices : ∀ (p : ProbabilityLaw X) c, (E p).val.outerSub c.elt =
    p.val.outerSub (j c).elt

theorem match_full (u : IsFitted X) (v : IsFitted Y)
    {μ : FiniteLaw X} (f : Random.IsFaithful μ.val) (g : Random.IsFaithful ν.val)
    (a : ∀ U, U ∈ Band.marks X) (b : ∀ U, U ∈ Band.marks Y)
    (e : Band Y ≃o Band X) :
    ∃ j, SameData (bandAction e) j := by
  obtain ⟨j,t⟩ := prices_full f a g b e
  refine ⟨j,full_pulls a e,full_pulls b e.symm,?_,?_⟩
  · intro p
    refine ⟨action_faithful (UniversalExtension.fitted u) g e,fun h => ?_⟩
    have k := action_faithful (UniversalExtension.fitted v) f e.symm (p := bandAction e p) h
    change Random.IsFaithful ((bandAction e).symm (bandAction e p)).val at k
    rwa [Equiv.symm_apply_apply] at k
  intro p c
  exact (((bandAction e p).finite.ordinary_iff.mpr
    ((bandAction e p).val.approximate_of_fitted v)) _).trans ((t p c).trans
      ((p.finite.ordinary_iff.mpr (p.val.approximate_of_fitted u)) _).symm)

end ProbabilityLaw

namespace CrowdedLogic
open FiniteLaw ProbabilityLaw
local notation "Y" => TopologicalSpace.Opens ℕ

theorem compare_discrete {X : Type} [SigmaFrame X] (a : Example X) :
    (¬ Nonempty (SigmaSublocale X ≃o SigmaSublocale Y)) ∧
    ∃ (E : ProbabilityLaw X ≃ ProbabilityLaw Y), ∃ j, SameData E j ∧
      ¬ ∃ H : SigmaSublocale Y → SigmaSublocale X, ∃ k : IsCoframeMap H,
        ProbabilityLaw.transport k = E := by
  have b : ∀ A : SigmaSublocale Y, IsComplemented A := SpatialRegions.discrete_all
  constructor
  · rintro ⟨e⟩
    obtain ⟨B,k⟩ := b (e densestSub)
    exact a.missing ⟨e.symm B,e.isCompl_iff.mpr (by rwa [e.apply_symm_apply])⟩
  obtain ⟨p,f⟩ := a.strict
  obtain ⟨ν,g⟩ := SpatialRegions.faithful (α := ℕ)
  obtain ⟨t⟩ := a.bands
  let e := (SpatialRegions.bands (α := ℕ)).trans t.symm
  obtain ⟨j,h⟩ := match_full (μ := p.finite) (Conditioning.fitted_of_clopens a.generated)
    (Conditioning.fitted_of_clopens SpatialRegions.discrete_generated) f g a.all
    (Band.marks_all b) e
  exact ⟨_,j,h,no_lift (μ := p.finite) f b (fun k => a.missing (k _)) e⟩

/-- Even within the regular, clopen-generated, faithfully measured class. -/
theorem failure :
    ClopenGenerated Y ∧ IsRegularσFrame Y ∧
    (∃ ν : FiniteLaw Y, Random.IsFaithful ν.val) ∧
    ∃ (X : Type) (_ : SigmaFrame X), Example X ∧ IsRegularσFrame X ∧
      (¬ Nonempty (SigmaSublocale X ≃o SigmaSublocale Y)) ∧
      ∃ (E : ProbabilityLaw X ≃ ProbabilityLaw Y), ∃ j, SameData E j ∧
        ¬ ∃ H : SigmaSublocale Y → SigmaSublocale X, ∃ k : IsCoframeMap H,
          ProbabilityLaw.transport k = E := by
  obtain ⟨X,s,a⟩ := exists_example
  exact ⟨SpatialRegions.discrete_generated,SpatialRegions.discrete_generated.regular,
    SpatialRegions.faithful,X,s,a,a.generated.regular,compare_discrete a⟩

end CrowdedLogic
end
