/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.SpatialBands
import LocaleLean.Integration.SubmaximalSpace
import LocaleLean.Integration.BandBoundary
import LocaleLean.Integration.RegularLogic

/-! # A regular logic with all bands marked but an uncomplemented null region

On the crowded example the extra region is the least dense sublocale.
Every support boundary is empty, and the full marking fails to see it.
-/

open TopologicalSpace SigmaSublocale SigmaValuation SigmaCompleteLattice
open LocaleLean.Integration Order
open scoped ENNReal
noncomputable section
namespace SpatialRegions
variable {α : Type*} [TopologicalSpace α]
local notation "X" => Opens α
local notation "L" => SigmaSublocale (Opens α)
local notation "C" => Clopen (SigmaSublocale (Opens α))
open FiniteLaw

def asClopen {U : Set α} (h : IsClopen U) : Clopen X where
  elt := ⟨U,h.isOpen⟩
  compl := ⟨Uᶜ,h.isClosed.isOpen_compl⟩
  isCompl' := IsCompl.of_eq (Opens.ext (Set.inter_compl_self _))
    (Opens.ext (Set.union_compl_self _))

theorem generated [Countable α] [Nonempty α]
    (b : ∀ U : Set α, IsOpen U → ∀ x ∈ U, ∃ V, IsClopen V ∧ x ∈ V ∧ V ⊆ U) :
    ClopenGenerated X := by
  intro U
  obtain ⟨e,s⟩ := exists_surjective_nat α
  have k (x : α) : ∃ c : Clopen X, c.elt ≤ U ∧ (x ∈ U → x ∈ c.elt) := by
    by_cases m : x ∈ U
    · obtain ⟨V,v,a,l⟩ := b _ U.isOpen x m
      exact ⟨asClopen v,l,fun _ => a⟩
    exact ⟨⊥,bot_le,fun h => (m h).elim⟩
  choose c l m using k
  refine ⟨c ∘ e,le_antisymm (σSup_le _ _ fun i => l _) ?_⟩
  intro x a
  obtain ⟨i,rfl⟩ := s x
  exact le_σSup (fun j => (c (e j)).elt) i (m _ a)

theorem discrete_all [DiscreteTopology α] [Countable α] [Nonempty α]
    (A : L) : IsComplemented A := by
  have hc : ComplementedLattice X :=
    ⟨fun U => ⟨_,(asClopen (U := (U : Set α))
      ⟨isClosed_discrete _,isOpen_discrete _⟩).isCompl'⟩⟩
  obtain ⟨V,rfl⟩ := closed_of_boolean_base (faithful (α := α)).choose_spec.principalIdeals hc A
  exact ⟨_,closedSub_isCompl_openSub V⟩

theorem discrete_generated [DiscreteTopology α] [Countable α] [Nonempty α] :
    ClopenGenerated X :=
  generated fun U a _ h => ⟨U,⟨isClosed_discrete _,a⟩,h,Set.Subset.rfl⟩

theorem empty_footprint [T1Space α] (k : ∀ x : α, ¬ IsOpen {x}) :
    footprint (densestSub : L) = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro x h
  exact (side (atom_compl x)).mp
    ((show atom x ≤ densestSub from h).trans (dense_away x (k x))) le_rfl

theorem unseen [T2Space α] [Countable α] [Nonempty α] (k : ∀ x : α, ¬ IsOpen {x})
    (μ : FiniteLaw X) : μ.price densestSub = 0 := by
  have e : Band.ofRegion (densestSub : L) = ⊥ := by
    apply bands.injective
    rw [bands_region,empty_footprint k,OrderIso.map_bot]
    rfl
  rw [← Band.region_price,e,SigmaValuation.map_bot]

end SpatialRegions
end

open SigmaValuation.FiniteLaw
namespace CrowdedLogic
variable (X : Type) [SigmaFrame X]

structure Example : Prop where
  generated : ClopenGenerated X
  strict : ∃ p : ProbabilityLaw X, Random.IsFaithful p.val
  bands : Nonempty (Band X ≃o Set ℕ)
  all : ∀ U, U ∈ Band.marks X
  bad : ¬ PartitionSound (SigmaSublocale X)
  no_basis : ¬ SigmaFrame.HasCountableBasis X
  dense : (densestSub : SigmaSublocale X) ≠ ⊥
  missing : ¬ IsComplemented (densestSub : SigmaSublocale X)
  zero : ∀ μ : FiniteLaw X, μ.price densestSub = 0

theorem exists_example : ∃ (Y : Type) (_ : SigmaFrame Y), Example Y := by
  obtain ⟨t,w,k,h,b⟩ := CrowdedBits.space
  refine ⟨Opens ℕ,inferInstance,SpatialRegions.generated b,
    ⟨SpatialRegions.law id,SpatialRegions.strict Function.surjective_id⟩,
    ⟨SpatialRegions.bands⟩,SpatialRegions.all_marked h,SpatialRegions.unsound h k,
    SpatialRegions.no_basis h k,SpatialRegions.dense_nonempty,
    SpatialRegions.dense_uncomplemented k,SpatialRegions.unseen k⟩

theorem boundary_empty (a : Example X) (U : Band X) : U.boundary = ⊥ := by
  obtain ⟨p,f⟩ := a.strict
  exact (Band.marked_boundary (μ := p.finite) f).mp (a.all U)

theorem outer_zero (a : Example X) (μ : FiniteLaw X) : μ.val.outerSub densestSub = 0 :=
  (μ.ordinary_iff.mpr (μ.val.approximate_of_fitted
    (Conditioning.fitted_of_clopens a.generated)) _).trans (a.zero μ)

end CrowdedLogic
