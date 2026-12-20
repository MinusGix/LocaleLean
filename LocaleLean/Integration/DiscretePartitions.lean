/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.BandPartitions
import LocaleLean.Integration.MarkedFaces
import LocaleLean.Integration.SpatialBands

/-! # A single test object for lifting maps of marked probabilities

Suppose probabilities separate opens. The marked face criterion works for maps
out of the probability space of X to all others if it works for maps
to the probabilities of the countable discrete space. If all finite
laws extend cocontinuously, this is exactly partition soundness.
-/

open scoped ENNReal
open SigmaValuation SigmaCompleteLattice NullMixtures
noncomputable section


open LocaleLean.Integration Order TopologicalSpace
open SigmaSublocale (openSub closedSub)
open ProbabilityLaw FiniteLaw
namespace SigmaValuation.FiniteLaw.Band
variable {X : Type*} [SigmaFrame X]
  {μ : FiniteLaw X} {w : ℕ → Clopen (SigmaSublocale X)}

local notation "D" => Opens ℕ

def digit (i : ℕ) : D := ⟨{i},isOpen_discrete _⟩

theorem digit_event (i : ℕ) :
    SpatialRegions.bands (observations D (digit i)) = {i} := by
  rw [observation_apply,SpatialRegions.bands_region]
  exact Set.ext fun _ => SpatialRegions.mem_open

theorem digit_join : σSup digit = ⊤ := by
  apply top_unique
  intro i _
  exact le_σSup digit i (show i ∈ digit i from rfl)

theorem digit_meet : (⨅ i, closedSub (digit i)) = ⊥ := by
  have e := (SigmaSublocale.closedSub_σSup_isGLB digit).2
  have z : closedSub (⊤ : D) = ⊥ := bot_unique fun U V _ =>
    show U ⊔ ⊤ = V ⊔ ⊤ by simp
  rw [digit_join,z] at e
  apply bot_unique
  apply e
  rintro _ ⟨i,rfl⟩
  exact iInf_le _ i

namespace FullPartition
variable (p : FullPartition w)

def toDiscrete (p : FullPartition w) : CompleteLatticeHom (Band D) (Band X) :=
  (partitionHom (f := mark X ∘ w) (fun _ _ n => (p.pair n).map (mark X)) p.full).comp
    (CompleteLatticeHom.OrderIso.toCompleteLatticeHom SpatialRegions.bands)

theorem at_digit (i : ℕ) : p.toDiscrete (observations D (digit i)) = mark X (w i) := by
  unfold toDiscrete
  rw [CompleteLatticeHom.comp_apply]
  have t : CompleteLatticeHom.OrderIso.toCompleteLatticeHom SpatialRegions.bands
      (observations D (digit i)) = {i} := digit_event i
  rw [t]
  change partialJoin (mark X ∘ w) {i} = _
  simp [partialJoin]

theorem pulls_faces :
    PullsFaces mix mix (markedFaces X) (markedFaces D) (pushBands p.toDiscrete) := by
  let a := pushBands_mix p.toDiscrete
  let l := pushBands_lift p.toDiscrete
  apply (pulls_iff_marks a l).mpr
  rw [← unique_pull a l (pushBands_price p.toDiscrete)]
  exact fun V _ => p.marked (SpatialRegions.bands V)

theorem cover_of_lift (f : Band.Separates X)
    {G : SigmaSublocale D → SigmaSublocale X} (k : IsCoframeMap G)
    (e : ProbabilityLaw.transport k = pushBands p.toDiscrete) : RegionsCover w ⊤ := by
  have r := pushBands_injective ((transport_eq_push k).symm.trans e)
  have m (i) : G (closedSub (digit i)) = (w i).compl := by
    let c : Clopen (SigmaSublocale X) := ⟨_,_,k.isCompl (openSub_isCompl_closedSub (digit i))⟩
    have j : mark X c = mark X (w i) := by
      change ofRegion (G (openSub (digit i))) = _
      rw [← bandMap_region k,r,← observation_apply,p.at_digit]
    exact congrArg Clopen.compl (mark_injective f j)
  apply RegionsCover.iff_meet.mpr
  simp only [← m,← k.map_iInf,digit_meet,k.map_bot]
  rfl

end FullPartition
end SigmaValuation.FiniteLaw.Band

namespace ProbabilityLaw
variable {X Y : Type*} [SigmaFrame X] [SigmaFrame Y] {μ : FiniteLaw X}

def LiftsMarked (X Y : Type*) [SigmaFrame X] [SigmaFrame Y] : Prop :=
  ∀ F : ProbabilityLaw X → ProbabilityLaw Y,
    PullsFaces mix mix (markedFaces X) (markedFaces Y) F →
      ∃ G : SigmaSublocale Y → SigmaSublocale X, ∃ k : IsCoframeMap G, transport k = F

theorem reflects_iff_discrete (f : Band.Separates X) :
    Band.ReflectsPartitions X ↔ LiftsMarked X (Opens ℕ) := by
  refine ⟨fun t _ h => ((pulls_iff_transport_of_reflection f t).mp h).exists,fun k => ?_⟩
  apply (Band.reflects_iff_top f).mpr
  intro w p
  obtain ⟨G,g,e⟩ := k _ p.pulls_faces
  exact p.cover_of_lift f g e

theorem lifts_from_discrete (f : Band.Separates X) (k : LiftsMarked X (Opens ℕ))
    (F : ProbabilityLaw X → ProbabilityLaw Y) :
    PullsFaces mix mix (markedFaces X) (markedFaces Y) F ↔
      ∃! G : SigmaSublocale Y → SigmaSublocale X, ∃ g : IsCoframeMap G, transport g = F :=
  pulls_iff_transport_of_reflection f ((reflects_iff_discrete f).mpr k)

theorem sound_iff_discrete (f : Band.Separates X) (u : UniversalExtension X) :
    PartitionSound (SigmaSublocale X) ↔ LiftsMarked X (Opens ℕ) :=
  (Band.reflects_iff u).symm.trans (reflects_iff_discrete f)

end ProbabilityLaw
end
