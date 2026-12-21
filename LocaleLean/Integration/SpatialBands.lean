/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.CountableHausdorff

/-! # Regular regions and probability on a countable Hausdorff space

For any T1 space the regular regions are exactly joins of point
regions. For a countable Hausdorff space they also classify the bands.
Every event is marked if all sets are locally closed.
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

def footprint (A : L) : Set α := {x | atom x ≤ A}

def onSet (S : Set α) : L := SupSet.sSup (atom '' S)

theorem onSet_le {S : Set α} {A : L} : onSet S ≤ A ↔ S ⊆ footprint A := by
  refine ⟨fun l x a => (_root_.le_sSup (Set.mem_image_of_mem atom a)).trans l,?_⟩
  exact fun h => _root_.sSup_le (by rintro _ ⟨x,a,rfl⟩; exact h a)

theorem complemented_join (c : C) : onSet (points c) = c.elt :=
  le_antisymm (onSet_le.mpr le_rfl) (points_le.mpr fun _ h =>
    _root_.le_sSup (Set.mem_image_of_mem _ h))

section TOne
variable [T1Space α]

theorem footprint_set (S : Set α) : footprint (onSet S) = S := by
  refine Set.Subset.antisymm ?_ (onSet_le.mp le_rfl)
  intro x h
  by_contra n
  have l : onSet S ≤ openSub (away x) := onSet_le.mpr fun y k =>
    mem_open.mpr (show y ≠ x from fun e => n (e ▸ k))
  exact (mem_open.mp ((show atom x ≤ _ from h).trans l)) rfl

theorem regular_eq (A : L) : ￢￢A = onSet (footprint A) := by
  refine le_antisymm ?_ (onSet_le.mpr fun x h =>
    (double_le_iff ⟨_,atom_compl x⟩).mpr h)
  rw [(basis_regions X).double]
  apply _root_.sSup_le
  rintro D ⟨⟨V,k⟩,l⟩
  apply (points_le (c := ⟨D,V,k⟩)).mpr
  intro x h
  exact _root_.le_sSup (Set.mem_image_of_mem _ ((show atom x ≤ D from h).trans l))

def regularSets : Band.RegularRegion X ≃o Set α where
  toFun A := footprint A.val
  invFun S := ⟨onSet S,by rw [regular_eq,footprint_set]⟩
  left_inv A := Subtype.ext ((regular_eq A.val).symm.trans A.property)
  right_inv S := footprint_set _
  map_rel_iff' := by
    intro A B
    change footprint A.val ⊆ footprint B.val ↔ A.val ≤ B.val
    exact onSet_le.symm.trans (by rw [← regular_eq,A.property])

theorem regular_complemented (h : ∀ S : Set α, IsLocallyClosed S) {A : L}
    (k : ￢￢A = A) : IsComplemented A := by
  obtain ⟨c,e⟩ := realized (h (footprint A))
  have j : A = c.elt := k.symm.trans ((regular_eq _).trans (e ▸ complemented_join c))
  exact j.symm ▸ (show IsComplemented c.elt from ⟨_,c.isCompl'⟩)

end TOne

variable [Countable α] [T2Space α] [Nonempty α]

def bands : Band X ≃o Set α :=
  (Band.regularBands (faithful (α := α)).choose_spec universal).symm.trans regularSets

theorem bands_region (A : L) : bands (Band.ofRegion A) = footprint A := by
  let r : Band.RegularRegion X := ⟨￢￢A,by rw [hnot_hnot_hnot]⟩
  have e : Band.regularBands (faithful (α := α)).choose_spec universal r = Band.ofRegion A :=
    (Band.region_eq_iff (faithful (α := α)).choose_spec universal).mpr
      (show ￢￢r.val = ￢￢A from r.property)
  rw [← e]
  unfold bands
  rw [OrderIso.trans_apply,OrderIso.symm_apply_apply]
  change footprint (￢￢A) = _
  rw [regular_eq,footprint_set]

theorem all_marked (h : ∀ S : Set α, IsLocallyClosed S) (U : Band X) :
    U ∈ Band.marks X := by
  obtain ⟨c,e⟩ := realized (h (bands U))
  exact ⟨c,bands.injective ((bands_region c.elt).trans e)⟩

theorem unsound (h : ∀ S : Set α, IsLocallyClosed S) (k : ∀ x : α, ¬ IsOpen {x}) :
    ¬ PartitionSound L := fun t => dense_uncomplemented k
  ((Band.marks_iff (faithful (α := α)).choose_spec t).mp (all_marked h) _)

theorem no_basis (h : ∀ S : Set α, IsLocallyClosed S) (k : ∀ x : α, ¬ IsOpen {x}) :
    ¬ SigmaFrame.HasCountableBasis X :=
  fun a => unsound h k (hitTests_regions a).sound

end SpatialRegions
end
