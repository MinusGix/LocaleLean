/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.PointRecovery
import LocaleLean.Integration.AvoidingRegions

/-! # When fair mixing gives the entire powerset of points

A countable list of points exhausts the band of a region exactly
when it meets every subregion capable of carrying a probability.
This distinguishes the two tests on point-free parts.
-/

open scoped ENNReal
open SigmaCompleteLattice
noncomputable section
namespace SigmaValuation.FiniteLaw
variable {X : Type*} [SigmaFrame X]
  {μ ν ρ τ : FiniteLaw X} {A B : SigmaSublocale X}
open LocaleLean.Integration Order
namespace Band
variable {Y : Type*} [SigmaFrame Y] {a b : Clopen (SigmaSublocale X)}
  {g : CompleteLatticeHom (Band Y) (Band X)}
variable {U V : Band X}

/-- The set of point probabilities in an event. -/
def pointSet (U : Band X) := {x : Point X | (points X x).val ≤ U}

theorem pointSet_def :
    pointSet U = ProbabilityLaw.atPoint ⁻¹' (ProbabilityLaw.face U).val := by
  ext x
  change (points X x).val ≤ U ↔ _
  rw [← ProbabilityLaw.face_le]
  change (ProbabilityLaw.face _).val ⊆ _ ↔ _
  rw [ProbabilityLaw.dirac_face,Set.singleton_subset_iff]
  rfl

theorem pointSet_region (A : SigmaSublocale X) :
    pointSet (ofRegion A) = Point.trace A := Set.ext fun p => point_le p

def pointEvent (S : Set (Point X)) : Band X := ⨆ p ∈ S, (points X p).val

theorem pointEvent_le {S : Set (Point X)} :
    pointEvent S ≤ U ↔ S ⊆ pointSet U := by
  simp only [pointEvent,iSup_le_iff]
  exact ⟨fun h x m => h x m,fun h x m => h m⟩

theorem pointSet_event (S : Set (Point X)) : pointSet (pointEvent S) = S := by
  refine Set.Subset.antisymm ?_ (pointEvent_le.mp le_rfl)
  intro p h
  obtain ⟨q,l⟩ := (points X p).property.le_iSup.mp h
  obtain ⟨m,t⟩ := (points X p).property.le_iSup.mp l
  have e : p = q := (points X).injective (Subtype.ext
    (((points X q).property.le_iff.mp t).resolve_left (points X p).property.ne_bot))
  exact e.symm ▸ m

theorem nonempty_pointSet :
    IsAtomic (Band X) ↔ ∀ U : Band X, U ≠ ⊥ → (pointSet U).Nonempty := by
  rw [isAtomic_iff]
  refine ⟨fun h U n => ?_,fun k U => or_iff_not_imp_left.mpr fun n => ?_⟩
  · obtain ⟨V,a,l⟩ := (h U).resolve_left n
    obtain ⟨p,e⟩ := (points X).surjective ⟨V,a⟩
    exact ⟨p,(congrArg Subtype.val e).le.trans l⟩
  obtain ⟨p,l⟩ := k U n
  exact ⟨_,(points X p).property,l⟩

theorem event_points (a : IsAtomic (Band X)) (U : Band X) :
    pointEvent (pointSet U) = U := by
  refine le_antisymm (pointEvent_le.mpr Set.Subset.rfl) ?_
  apply isCompl_compl.le_left_iff.mpr
  apply disjoint_iff.mpr
  by_contra n
  obtain ⟨p,l⟩ := nonempty_pointSet.mp a _ n
  obtain ⟨u,v⟩ := le_inf_iff.mp (show (points X p).val ≤ _ from l)
  exact (points X p).property.ne_bot (bot_unique (isCompl_compl.disjoint
    (show (points X p).val ≤ pointEvent (pointSet U) from le_iSup₂_of_le p u le_rfl) v))

theorem atomic_bands_iff : IsAtomic (Band X) ↔ pointEvent (Set.univ : Set (Point X)) = ⊤ := by
  refine ⟨fun a => (show pointSet (⊤ : Band X) = Set.univ from Set.eq_univ_of_forall
    fun _ => show (points X _).val ≤ _ from le_top) ▸ event_points a ⊤,
    fun k => nonempty_pointSet.mpr fun U n => ?_⟩
  by_contra m
  have l : (Set.univ : Set (Point X)) ⊆ pointSet Uᶜ := fun p _ =>
    le_compl_iff_disjoint_right.mpr ((points X p).property.not_le_iff_disjoint.mp
      (fun r => m ⟨p,r⟩))
  exact n (bot_unique (isCompl_compl.disjoint le_rfl
    (le_top.trans (k.ge.trans (pointEvent_le.mpr l)))))

def powerset (a : IsAtomic (Band X)) : Band X ≃o Set (Point X) where
  toFun := pointSet
  invFun := pointEvent
  left_inv := event_points a
  right_inv := pointSet_event
  map_rel_iff' := by
    intro U V
    exact ⟨fun l => (event_points a U).ge.trans (pointEvent_le.mpr l),
      fun l _ t => le_trans t l⟩

/-- A countable test on the probability-bearing subregions. -/
theorem countable_points {S : Set (Point X)} (c : S.Countable) :
    ofRegion A ≤ pointEvent S ↔
      ∀ D ≤ A, CarriesProbability D → (S ∩ Point.trace D).Nonempty := by
  rcases S.eq_empty_or_nonempty with rfl | k
  · simp only [pointEvent,Set.mem_empty_iff_false,iSup_of_empty',sSup_empty,iSup_bot,
      le_bot_iff,ofRegion_bot_iff,Set.empty_subset,inf_of_le_left,Set.not_nonempty_empty,
      imp_false]
    exact ⟨fun m D l h => m (by
      obtain ⟨μ,t,g⟩ := carries_iff_carrier.mp h
      exact carries_iff_carrier.mpr ⟨μ,t,g.trans l⟩),fun h => h A le_rfl⟩
  obtain ⟨p,rfl⟩ := c.exists_eq_range k
  have e : pointEvent (Set.range p) = ⨆ i, ofRegion (SigmaSublocale.kernel (p i)) := by
    unfold pointEvent
    rw [iSup_range]
    rfl
  rw [e,cover_iff]
  constructor
  · intro t D l m
    by_contra z
    exact t D l (fun i => ((p i).kernel_atom.not_le_iff_disjoint.mp
      (fun g => z ⟨_,Set.mem_range_self i,Point.trace_mem.mpr g⟩)).symm) m
  intro t D l r m
  obtain ⟨q,⟨i,rfl⟩,u⟩ := t D l m
  exact (p i).kernel_ne_bot (bot_unique ((r i) (Point.trace_mem.mp u) le_rfl))

theorem atomic_of_bands (a : IsAtomic (Band X)) (t : Detects X) :
    IsAtomic (SigmaSublocale X) := by
  apply Point.atomic_iff.mpr
  intro A n
  rw [← pointSet_region]
  exact nonempty_pointSet.mp a _ (fun e => ofRegion_bot_iff.mp e (t A n))

theorem countable_iff [Countable (Point X)] :
    IsAtomic (Band X) ↔
      ∀ A : SigmaSublocale X, CarriesProbability A → (Point.trace A).Nonempty := by
  rw [atomic_bands_iff,← top_le_iff,← region_map.map_top,countable_points (Set.countable_univ)]
  simp

theorem atomic_countable [Countable (Point X)] (t : IsAtomic (SigmaSublocale X)) :
    IsAtomic (Band X) :=
  countable_iff.mpr fun _ h => Point.atomic_iff.mp t _ (fun e =>
    ofRegion_bot_iff.mp (e ▸ region_map.map_bot) h)

end Band
end SigmaValuation.FiniteLaw
end
