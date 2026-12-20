/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.MixtureDeterminism

/-! # Recovering coframe maps from probabilities with marked faces

Mark a face when it consists of the probabilities carried by some
complemented region. Inverse image has to preserve this family and
its orthogonal complements. No region names are part of the data.
-/

open scoped ENNReal
open SigmaValuation SigmaCompleteLattice NullMixtures
noncomputable section


namespace NullMixtures

/-- Tests on two abstract midpoint structures with designated faces. -/
def PullsFaces {D E : Type*} (m : D → D → D) (n : E → E → E)
    (P : Set (Set D)) (Q : Set (Set E)) (F : D → E) : Prop :=
  (∀ p q, F (m p q) = n (F p) (F q)) ∧
    ∀ W ∈ Q, F ⁻¹' W ∈ P ∧ F ⁻¹' orth n W = orth m (F ⁻¹' W)

end NullMixtures

open LocaleLean.Integration Order
namespace ProbabilityLaw
open FiniteLaw
variable {X Y Z : Type*} [SigmaFrame X] [SigmaFrame Y] [SigmaFrame Z]
  {F : ProbabilityLaw X → ProbabilityLaw Y} {p q : ProbabilityLaw X}
  {U V : Band X} {h : CompleteLatticeHom (Band Y) (Band X)}
variable {G : SigmaSublocale Y → SigmaSublocale X} {μ : FiniteLaw X}

def markedFaces (X : Type*) [SigmaFrame X] : Set (Set (ProbabilityLaw X)) :=
  Set.range fun c => (face (Band.mark X c)).val

theorem marked_iff : (face U).val ∈ markedFaces X ↔ U ∈ Band.marks X := by
  constructor
  · rintro ⟨c,e⟩
    exact ⟨c,face_ext (Set.ext_iff.mp e)⟩
  rintro ⟨c,rfl⟩
  exact Set.mem_range_self _

/-- Even the inclusion order of these subsets alone recovers the Boolean
order on complemented regions. -/
def markedIso (f : Band.Separates X) :
    Clopen (SigmaSublocale X) ≃o markedFaces X :=
  OrderEmbedding.orderIso (f := {
    toFun := fun c => (face (Band.mark X c)).val
    inj' := fun _ _ e => Band.mark_injective f (face_ext (Set.ext_iff.mp e))
    map_rel_iff' := fun {_ _} => face_le.trans (Band.mark_le f) })

theorem marked_zero (c : Clopen (SigmaSublocale X)) :
    {p : ProbabilityLaw X | p.finite.price c.elt = 0} ∈ markedFaces X := by
  rw [← face_not_region]
  apply marked_iff.mpr
  exact ⟨cᶜ,map_compl' (Band.mark X) c⟩

theorem pulls_lifts (k : PullsFaces mix mix (markedFaces X) (markedFaces Y) F) :
    Lifts mix mix F := by
  apply (lifts_iff_obs k.1).mpr
  intro y
  have t := (k.2 _ (Set.mem_range_self (f := fun c => (face (Band.mark Y c)).val)
    (Clopen.ofOpenSub y))).2
  apply face_ext
  intro p
  rw [face_compl,face_pre,face_pre,face_compl]
  exact Set.ext_iff.mp t p

theorem pulls_iff_marks (a : ∀ p q, F (mix p q) = mix (F p) (F q))
    (l : Lifts mix mix F) :
    PullsFaces mix mix (markedFaces X) (markedFaces Y) F ↔
      Set.MapsTo (pullBands a l) (Band.marks Y) (Band.marks X) := by
  constructor
  · intro k U m
    apply marked_iff.mp
    change (face (preBand a U)).val ∈ _
    rw [face_pre]
    exact (k.2 _ (marked_iff.mpr m)).1
  intro h
  refine ⟨a,?_⟩
  rintro _ ⟨c,rfl⟩
  rw [← face_pre a]
  exact ⟨marked_iff.mpr (h (Set.mem_range_self c)),(lifts_iff_orth a).mp l _
    (face _).property |>.trans (congrArg (orth mix) (face_pre a _).symm)⟩

theorem transport_faces (k : IsCoframeMap G) :
    PullsFaces mix mix (markedFaces X) (markedFaces Y) (transport k) :=
  (pulls_iff_marks (transport_mix k) (lifts_transport k)).mpr (bandMap_marks k)

/-- The full criterion on a map of probabilities. -/
theorem pulls_iff_transport_of_reflection (f : Band.Separates X)
    (t : Band.ReflectsPartitions X) :
    PullsFaces mix mix (markedFaces X) (markedFaces Y) F ↔
      ∃! G : SigmaSublocale Y → SigmaSublocale X, ∃ k : IsCoframeMap G,
        transport k = F := by
  constructor
  · intro k
    have l := pulls_lifts k
    have e : F = pushBands (pullBands k.1 l) := eq_pushBands.mpr (pulls k.1 l)
    exact e.symm ▸ (lift_push_iff_of_reflection f t).mp ((pulls_iff_marks k.1 l).mp k)
  rintro ⟨_,⟨h,rfl⟩,_⟩
  exact transport_faces h

theorem pulls_iff_transport (f : Band.Separates X)
    (t : PartitionSound (SigmaSublocale X)) :
    PullsFaces mix mix (markedFaces X) (markedFaces Y) F ↔
      ∃! G : SigmaSublocale Y → SigmaSublocale X, ∃ k : IsCoframeMap G,
        transport k = F :=
  pulls_iff_transport_of_reflection f (Band.reflects_of_sound t)

end ProbabilityLaw
end
