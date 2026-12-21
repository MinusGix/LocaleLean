/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.CountableBooleanPoints
import LocaleLean.Integration.CountableClassification
import LocaleLean.Integration.ActualEvents

/-! # Realizing an arbitrary partition by a Boolean σ-frame

A test on the old points and the labels is allowed when, outside
a countable set, each old point has its label's truth value.
-/

open LocaleLean.Integration SigmaValuation SigmaCompleteLattice
open Order AtomFamily
open SigmaSublocale (openSub kernel)
open scoped ENNReal
noncomputable section
namespace CountableRemainder.PartitionEvents
variable {α ι : Type*} (u : α → ι)

@[instance_reducible] def measurable : MeasurableSpace (α ⊕ ι) where
  MeasurableSet' U :=
    ∃ S : Set α, S.Countable ∧ ∀ x ∉ S, Sum.inl x ∈ U ↔ Sum.inr (u x) ∈ U
  measurableSet_empty := ⟨∅,Set.countable_empty,fun _ _ => Iff.rfl⟩
  measurableSet_compl U h := by
    obtain ⟨S,c,t⟩ := h
    exact ⟨S,c,fun x l => not_congr (t x l)⟩
  measurableSet_iUnion f h := by
    choose S c t using h
    refine ⟨⋃ i, S i,Set.countable_iUnion c,fun x l => ?_⟩
    rw [Set.mem_iUnion,Set.mem_iUnion]
    exact exists_congr fun i => t i x fun k => l (Set.mem_iUnion.mpr ⟨i,k⟩)

def measure : @MeasureTheory.Measure (α ⊕ ι) (measurable u) :=
  letI := measurable u
  0

abbrev Logic := @ActualEvents.Events (α ⊕ ι) (measurable u) (measure u)
abbrev Region := SigmaSublocale (Logic u)

theorem boolean : ComplementedLattice (Logic u) :=
  @ActualEvents.boolean _ (measurable u) (measure u)
theorem fitted : SigmaSublocale.IsFitted (Logic u) := @ActualEvents.fit _ (measurable u) (measure u)

def eval (x : α ⊕ ι) : Point (Logic u) :=
  @AlmostOpen.eval _ (measurable u) ⊥ (measure u) x

abbrev added (i : ι) := eval u (Sum.inr i)
abbrev point (i : ι) := kernel (added u i)
abbrev Pieces := ↥(zeros (point u))

def block (i : ι) : Logic u :=
  @ActualEvents.test _ (measurable u) (measure u)
    (Sum.elim u id ⁻¹' {i}) ⟨∅,Set.countable_empty,fun _ _ => Iff.rfl⟩

def cut (i : ι) := openSub (block u i)

theorem single : Singles (point u) (cut u) := by
  intro i
  refine ⟨⟨_,openSub_isCompl_closedSub _⟩,Set.ext fun j => ?_⟩
  exact (added u j).kernel_le_open_iff _

theorem injective : Function.Injective (added u) :=
  fun i j k => (index_iff (single u) j i).mp (congrArg kernel k).le

def test (S : Small α) : Logic u :=
  @ActualEvents.test _ (measurable u) (measure u) (Sum.inl '' S.val)
    ⟨_,S.property,fun _ n => by simp [n]⟩

theorem test_le {S T : Small α} : test u S ≤ test u T ↔ S ≤ T :=
  Set.image_subset_image_iff Sum.inl_injective

theorem test_zero (S : Small α) : openSub (test u S) ∈ zeros (point u) := by
  intro i l
  have m := ((added u i).kernel_le_open_iff _).mp l
  change Sum.inr i ∈ Sum.inl '' S.val at m
  simp at m

theorem small_open {V : Logic u} (t : ∀ i, ¬ added u i V) :
    ∃ S, test u S = V := by
  obtain ⟨S,c,m⟩ := V.property.1
  let T : Small α := ⟨Sum.inl ⁻¹' V.val,c.mono fun x k =>
    by_contra fun l => t (u x) ((m x l).mp k)⟩
  refine ⟨T,Subtype.ext (Set.ext ?_)⟩
  rintro (x|i)
  · change Sum.inl x ∈ Sum.inl '' (Sum.inl ⁻¹' V.val) ↔ Sum.inl x ∈ V.val
    simp
  change Sum.inr i ∈ Sum.inl '' T.val ↔ Sum.inr i ∈ V.val
  exact iff_of_false (by simp) (t i)

def dot (x : α) := test u (one x)

theorem dot_region (x : α) : openSub (dot u x) = kernel (eval u (Sum.inl x)) := by
  refine le_antisymm (fun U V k => ?_) (((eval u (Sum.inl x)).kernel_le_open_iff _).mpr
    (Set.mem_image_of_mem _ rfl))
  change U ⊓ dot u x = V ⊓ dot u x
  have t : Sum.inl x ∈ U.val ↔ Sum.inl x ∈ V.val := (show _ = _ from k).to_iff
  apply Subtype.ext
  change U.val ∩ (Sum.inl '' {x}) = V.val ∩ (Sum.inl '' {x})
  rw [Set.image_singleton]
  ext y
  simp only [Set.mem_inter_iff,Set.mem_singleton_iff]
  exact and_congr_left (by rintro rfl; exact t)

end CountableRemainder.PartitionEvents
end
