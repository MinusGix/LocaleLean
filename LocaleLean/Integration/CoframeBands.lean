/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.BandMarks
import LocaleLean.Integration.BandSymmetry
import LocaleLean.Integration.TransportProbability

/-! # Functoriality of bands and the exact criterion for lifting to regions -/

open scoped ENNReal
open SigmaValuation SigmaCompleteLattice NullMixtures
noncomputable section

open LocaleLean.Integration Order
namespace ProbabilityLaw
open FiniteLaw
variable {X Y Z : Type*} [SigmaFrame X] [SigmaFrame Y] [SigmaFrame Z]
  {F : ProbabilityLaw X → ProbabilityLaw Y} {p q : ProbabilityLaw X}
  {U V : Band X} {h : CompleteLatticeHom (Band Y) (Band X)}
variable {G H : SigmaSublocale Y → SigmaSublocale X} {μ : FiniteLaw X}

/-- The complete Boolean map induced by a coframe map on regions. -/
def bandMap (k : IsCoframeMap G) : CompleteLatticeHom (Band Y) (Band X) :=
  pullBands (transport_mix k) (lifts_transport k)

theorem transport_eq_push (k : IsCoframeMap G) : transport k = pushBands (bandMap k) :=
  eq_pushBands.mpr (pulls (transport_mix k) (lifts_transport k))

theorem bandMap_region (k : IsCoframeMap G) (A : SigmaSublocale Y) :
    bandMap k (Band.ofRegion A) = Band.ofRegion (G A) := by
  apply band_ext
  intro p
  rw [← pushBands_price,← transport_eq_push,onBands_apply,onBands_apply,
    Band.region_price,Band.region_price]
  exact p.finite.transport_price k A

theorem bandMap_comp {J : SigmaSublocale Z → SigmaSublocale Y}
    (k : IsCoframeMap G) (l : IsCoframeMap J) :
    bandMap (l.comp k) = (bandMap k).comp (bandMap l) := by
  apply Band.complete_ext
  intro z
  rw [Band.observation_apply,bandMap_region,CompleteLatticeHom.comp_apply,bandMap_region,
    bandMap_region]
  rfl

theorem bandMap_marks (k : IsCoframeMap G) :
    Set.MapsTo (bandMap k) (Band.marks Y) (Band.marks X) := by
  rintro _ ⟨c,rfl⟩
  exact ⟨⟨_,_,k.isCompl c.isCompl'⟩,(bandMap_region k c.elt).symm⟩

/-- Joint separation in the target of the coframe map gives uniqueness. -/
theorem bandMap_unique (f : Band.Separates X)
    (k : IsCoframeMap G) (l : IsCoframeMap H) (e : bandMap k = bandMap l) : G = H := by
  apply k.clopen_ext (basis_regions Y) l
  intro c
  let a : Clopen (SigmaSublocale X) := ⟨_,_,k.isCompl c.isCompl'⟩
  let b : Clopen (SigmaSublocale X) := ⟨_,_,l.isCompl c.isCompl'⟩
  have r : Band.mark X a = Band.mark X b :=
    (bandMap_region k _).symm.trans ((congrArg (fun u : CompleteLatticeHom
      (Band Y) (Band X) => u (Band.ofRegion c.elt)) e).trans (bandMap_region l _))
  exact congrArg Clopen.elt (Band.mark_injective f r)

theorem transport_unique (f : Band.Separates X)
    (k : IsCoframeMap G) (l : IsCoframeMap H) (e : transport k = transport l) : G = H :=
  bandMap_unique f k l (pushBands_injective
    ((transport_eq_push k).symm.trans (e.trans (transport_eq_push l))))

/-- A complete Boolean map lifts exactly when it respects the complemented marks.
Only the target of the region map needs the two hypotheses. -/
theorem lift_marks_iff_of_reflection (f : Band.Separates X) (t : Band.ReflectsPartitions X) :
    Set.MapsTo h (Band.marks Y) (Band.marks X) ↔
      ∃! G : SigmaSublocale Y → SigmaSublocale X, ∃ k : IsCoframeMap G, bandMap k = h := by
  constructor
  · intro m
    have k := (Band.unmark_respects_of_reflection f t m).coframe (basis_regions Y)
      SigmaSublocale.countableMeets_bot
    have e : bandMap k = h := by
      apply Band.complete_ext
      intro y
      rw [Band.observation_apply,bandMap_region]
      change Band.ofRegion (onCoframe _ (Clopen.ofOpenSub y).elt) = _
      rw [onCoframe_elt]
      exact Band.mark_unmark f m (Clopen.ofOpenSub y)
    refine ⟨_,⟨k,e⟩,?_⟩
    rintro _ ⟨l,r⟩
    exact bandMap_unique f l k (r.trans e.symm)
  rintro ⟨_,⟨k,rfl⟩,_⟩
  exact bandMap_marks k

theorem lift_marks_iff (f : Band.Separates X) (t : PartitionSound (SigmaSublocale X)) :
    Set.MapsTo h (Band.marks Y) (Band.marks X) ↔
      ∃! G : SigmaSublocale Y → SigmaSublocale X, ∃ k : IsCoframeMap G, bandMap k = h :=
  lift_marks_iff_of_reflection f (Band.reflects_of_sound t)

theorem lift_push_iff_of_reflection (f : Band.Separates X) (t : Band.ReflectsPartitions X) :
    Set.MapsTo h (Band.marks Y) (Band.marks X) ↔
      ∃! G : SigmaSublocale Y → SigmaSublocale X, ∃ k : IsCoframeMap G,
        transport k = pushBands h := by
  rw [lift_marks_iff_of_reflection f t]
  apply existsUnique_congr
  intro H
  exact exists_congr fun k => by rw [transport_eq_push,pushBands_injective.eq_iff]

theorem lift_push_iff (f : Band.Separates X) (t : PartitionSound (SigmaSublocale X)) :
    Set.MapsTo h (Band.marks Y) (Band.marks X) ↔
      ∃! G : SigmaSublocale Y → SigmaSublocale X, ∃ k : IsCoframeMap G,
        transport k = pushBands h :=
  lift_push_iff_of_reflection f (Band.reflects_of_sound t)

end ProbabilityLaw
end
