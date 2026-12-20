/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.PartitionRows
import LocaleLean.Integration.ReapingNumber

/-! # Each atom missed by the cells of a partition gives a free ultrafilter

The rows from tests for containing the atom form a base. Each row
contains the support of a complemented neighbourhood of the atom.
Intersecting two such neighbourhoods gives the directedness.
-/

open Cardinal Set Filter
noncomputable section
namespace PartitionCardinal

theorem Monochrome.of_directed {F : Set (Set ℕ)} (m : Monochrome F)
    (d : ∀ s ∈ F, ∀ t ∈ F, ∃ w ∈ F, w ⊆ s ∩ t) : FreeBase F := by
  obtain ⟨v,k,_⟩ := m.2 ∅
  let f : Filter ℕ := {
    sets := {S | ∃ s ∈ F, s ⊆ S}
    univ_sets := ⟨v,k,subset_univ _⟩
    sets_of_superset := by
      rintro _ _ ⟨s,g,e⟩ l
      exact ⟨s,g,e.trans l⟩
    inter_sets := by
      rintro _ _ ⟨s,h,e⟩ ⟨t,g,u⟩
      obtain ⟨w,r,l⟩ := d s h t g
      exact ⟨w,r,l.trans (inter_subset_inter e u)⟩ }
  have test (S : Set ℕ) : Sᶜ ∉ f ↔ S ∈ f := by
    refine ⟨fun z => ?_,?_⟩
    · obtain ⟨s,h,e|e⟩ := m.2 S
      · exact ⟨s,h,e⟩
      exact (z ⟨s,h,e⟩).elim
    rintro ⟨s,h,e⟩ ⟨t,g,u⟩
    obtain ⟨w,r,l⟩ := d s h t g
    obtain ⟨i,a⟩ := (m.1 _ r).nonempty
    exact u (l a).2 (e (l a).1)
  refine ⟨Ultrafilter.ofComplNotMemIff f test,?_,fun _ => Iff.rfl⟩
  intro S h
  apply (test S).mp
  rintro ⟨s,g,e⟩
  exact m.1 s g ((mem_cofinite.mp h).subset e)

end PartitionCardinal
end

open LocaleLean.Integration PartitionCardinal
namespace Order.PartitionSum
variable {ι : Type*} {L : Type*} [Coframe L]
  {D : L} {W : ι → L} {f : ℕ → Clopen L} {a : Clopen L}

theorem monochrome (h : PartitionSum f a) (m : Misses f a D)
    (t : HitTests D W) : Monochrome (Set.range (row f ∘ W)) := by
  refine ⟨?_,fun S => ?_⟩
  · rintro _ ⟨i,rfl⟩
    exact h.rows_infinite m t i
  obtain ⟨i,k⟩ := h.rows_decide m t S
  exact ⟨_,Set.mem_range_self i,k⟩

theorem shrink_row (f : ℕ → Clopen L) (atom : IsAtom D)
    (t : HitTests D W) (i : ι) :
    ∃ c : Clopen L, D ≤ c.elt ∧ ∀ j ∉ row f (W i), f j ≤ cᶜ := by
  classical
  have e : D ≤ W i := by
    have r := (atom.le_iff.mp (inf_le_left (a := D) (b := W i))).resolve_left
      (mt disjoint_iff.mpr ((t.below _).mp le_rfl i))
    exact r.ge.trans inf_le_right
  let g := fun j => if j ∈ row f (W i) then ⊥ else (f j).elt
  have d (j) : Disjoint (g j) (W i) := by
    unfold g
    split_ifs with k
    · exact disjoint_bot_left
    exact not_not.mp k
  obtain ⟨c,l,p⟩ := t.separate i g d
  refine ⟨c,e.trans l,fun j z => c.isCompl'.le_right_iff.mpr ?_⟩
  simpa only [g,ite_eq_right z] using p j

theorem free_base (h : PartitionSum f a) (m : Misses f a D)
    (t : HitTests D W) (atom : IsAtom D) : FreeBase (Set.range (row f ∘ W)) := by
  apply (h.monochrome m t).of_directed
  rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
  obtain ⟨c,e,u⟩ := shrink_row f atom t i
  obtain ⟨v,g,w⟩ := shrink_row f atom t j
  obtain ⟨k,l⟩ := t.inside m.ne (c ⊓ v) (le_inf e g)
  exact ⟨_,Set.mem_range_self k,Set.subset_inter
    (row_subset (l.trans inf_le_left) u) (row_subset (l.trans inf_le_right) w)⟩

end Order.PartitionSum
