/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.PartitionImages
import LocaleLean.Integration.BandGeneration
import LocaleLean.Integration.BandKernel
import LocaleLean.Integration.ClopenSublocale

/-! # Marking the bands represented by complemented regions -/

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

/-- The band carried by a complemented region. -/
def mark (X : Type*) [SigmaFrame X] :
    BoundedLatticeHom (Clopen (SigmaSublocale X)) (Band X) where
  toFun c := ofRegion c.elt
  map_inf' _ _ := region_inf _ _
  map_sup' _ _ := region_sup _ _
  map_bot' := region_map.map_bot
  map_top' := region_map.map_top

def marks (X : Type*) [SigmaFrame X] : Set (Band X) := Set.range (mark X)

theorem mark_apply (a : Clopen (SigmaSublocale X)) : mark X a = ofRegion a.elt := rfl

theorem mark_open (x : X) : mark X (Clopen.ofOpenSub x) = observations X x := rfl

/-- Joint separation of observations by the probabilities. No single
law need be faithful or even charge all nonempty opens. -/
def Separates (X : Type*) [SigmaFrame X] : Prop :=
  ∀ x y : X, (∀ p : ProbabilityLaw X, p x = p y) → x = y

theorem separates_iff_observations : Separates X ↔ Function.Injective (observations X) := by
  refine ⟨fun k x y e => k x y fun p => ?_,fun k x y e => k ?_⟩
  · rw [← ProbabilityLaw.onBands_observation p x,e,ProbabilityLaw.onBands_observation]
  apply ProbabilityLaw.band_ext
  intro p
  rw [ProbabilityLaw.onBands_observation,ProbabilityLaw.onBands_observation,e p]

theorem separates_of_faithful (f : Random.IsFaithful μ.val) : Separates X := by
  apply separates_iff_observations.mpr
  intro x y e
  have t : observations X (x ⊓ y) = observations X x := by rw [SigmaFrameHom.map_inf,e,inf_idem]
  have k : x ⊓ y = x :=
    f _ _ inf_le_left (by rw [← observation_price μ,← observation_price μ,t])
  exact k.symm.trans (f _ _ inf_le_right (by rw [← observation_price μ,← observation_price μ,t,e]))

theorem top_of_band (f : Separates X) (e : ofRegion A = ⊤) : A = ⊤ := by
  apply top_unique
  intro x y r
  apply f
  intro p
  have l := mem_region.mp (show p.finite ∈ ofRegion A by rw [e]; exact mem_top _)
  obtain ⟨a,b⟩ := (p.finite.carrier_rel x y).mp (l _ _ r)
  exact a.trans b.symm

theorem mark_le (f : Separates X) : mark X a ≤ mark X b ↔ a ≤ b := by
  refine ⟨fun k => ?_,fun h => region_map.mono h⟩
  have m : mark X (b ⊔ aᶜ) = ⊤ := by
    rw [SupHomClass.map_sup,map_compl']
    exact top_unique (sup_compl_eq_top.ge.trans (sup_le_sup_right k _))
  have t : b.elt ⊔ a.compl = ⊤ := top_of_band f m
  change a.elt ≤ b.elt
  simpa only [top_inf_eq] using a.isCompl'.inf_left_le_of_le_sup_right t.ge

theorem mark_injective (f : Separates X) : Function.Injective (mark X) :=
  fun _ _ e => le_antisymm ((mark_le f).mp e.le) ((mark_le f).mp e.ge)

theorem separates_iff_mark : Separates X ↔ Function.Injective (mark X) := by
  refine ⟨mark_injective,fun k => separates_iff_observations.mpr fun x y e => ?_⟩
  exact SigmaSublocale.openSub_injective (congrArg Clopen.elt
    (k (a₁ := Clopen.ofOpenSub x) (a₂ := Clopen.ofOpenSub y) e))

/-- Genuine covers always give joins of bands, even when region joins
in general fail to do so. -/
theorem mark_cover {w : ℕ → Clopen (SigmaSublocale X)} (h : RegionsCover w a) :
    mark X a = ⨆ i, mark X (w i) := by
  have e : ofRegion a.compl = ⨅ i, ofRegion (w i).compl := by
    rw [← region_map.map_iInf,RegionsCover.iff_meet.mp h]
  simpa only [top_inf_eq,mark_apply] using local_join_of_complements
    (region_map.isCompl a.isCompl') (fun i => region_map.isCompl (w i).isCompl') e ⊤

theorem mark_lub (f : Separates X) {w : ℕ → Clopen (SigmaSublocale X)}
    {S : Set ℕ} (e : mark X a = ⨆ i ∈ S, mark X (w i)) :
    IsLUB (w '' S) a := by
  refine ⟨?_,fun b m => (mark_le f).mp ?_⟩
  · rintro _ ⟨i,t,rfl⟩
    exact (mark_le f).mp ((le_iSup₂_of_le i t le_rfl).trans e.ge)
  rw [e]
  exact iSup₂_le fun i t => (mark_le f).mpr (m ⟨i,t,rfl⟩)

/-- The Boolean map underlying a map of band algebras which preserves
the marked subset. -/
def unmark (f : Separates X) (h : Set.MapsTo g (marks Y) (marks X)) :
    BoundedLatticeHom (Clopen (SigmaSublocale Y)) (Clopen (SigmaSublocale X)) := by
  have r (c : Clopen (SigmaSublocale Y)) : ∃ a, mark X a = g (mark Y c) :=
    h (Set.mem_range_self c)
  let k c := Classical.choose (r c)
  have e (c) : mark X (k c) = g (mark Y c) := Classical.choose_spec (r c)
  refine ⟨⟨⟨k,?_⟩,?_⟩,?_,?_⟩
  · intro a b
    apply mark_injective f
    rw [e,SupHomClass.map_sup,SupHomClass.map_sup,SupHomClass.map_sup,e,e]
  · intro a b
    apply mark_injective f
    rw [e,map_inf,map_inf,map_inf,e,e]
  · apply mark_injective f
    rw [e,map_top,map_top,map_top]
  apply mark_injective f
  rw [e,BotHomClass.map_bot,BotHomClass.map_bot,BotHomClass.map_bot]

theorem mark_unmark (f : Separates X) (h : Set.MapsTo g (marks Y) (marks X))
    (a : Clopen (SigmaSublocale Y)) : mark X (unmark f h a) = g (mark Y a) :=
  Classical.choose_spec (show ∃ b, mark X b = g (mark Y a) from h (Set.mem_range_self a))

/-- Soundness only for partitions whose full join is preserved in the bands. -/
def ReflectsPartitions (X : Type*) [SigmaFrame X] : Prop :=
  ∀ ⦃w : ℕ → Clopen (SigmaSublocale X)⦄ ⦃a⦄, PartitionSum w a →
    mark X a = ⨆ i, mark X (w i) → RegionsCover w a

theorem reflects_of_sound (t : PartitionSound (SigmaSublocale X)) : ReflectsPartitions X :=
  fun _ _ p _ => t p

theorem unmark_respects_of_reflection (f : Separates X)
    (t : ReflectsPartitions X) (h : Set.MapsTo g (marks Y) (marks X)) :
    RespectsCovers (unmark f h) := by
  intro w c p k
  have l : mark X (unmark f h c) = ⨆ i, mark X (unmark f h (w i)) := by
    simp only [mark_unmark,mark_cover k,map_iSup]
  refine t ((k.partition p).image ?_) l
  refine ⟨?_,fun b m => (mark_le f).mp ?_⟩
  · rintro _ ⟨i,rfl⟩
    exact OrderHomClass.mono _ (k.le i)
  rw [l]
  exact iSup_le fun i => (mark_le f).mpr (m (Set.mem_range_self i))

theorem unmark_respects (f : Separates X)
    (t : PartitionSound (SigmaSublocale X)) (h : Set.MapsTo g (marks Y) (marks X)) :
    RespectsCovers (unmark f h) :=
  unmark_respects_of_reflection f (reflects_of_sound t) h

end Band
end SigmaValuation.FiniteLaw
end
