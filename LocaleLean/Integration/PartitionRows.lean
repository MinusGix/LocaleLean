/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.ComplementedReconstruction

/-! # How a missed region gives a family with no common splitter

A test may be a countably filtered meet of complemented elements.
For the passage to rows of integers it only needs to be separable
by a single complemented element from any countable sequence it misses.
-/

open LocaleLean.Integration

namespace Order
variable {ι : Type*} {L : Type*} [Coframe L]

/-- Containment of `D` can be tested by meeting each `W i`. -/
structure HitTests (D : L) (W : ι → L) : Prop where
  below : ∀ Y, D ≤ Y ↔ ∀ i, ¬ Disjoint Y (W i)
  separate : ∀ i (g : ℕ → L), (∀ n, Disjoint (g n) (W i)) →
    ∃ c : Clopen L, W i ≤ c.elt ∧ ∀ n, Disjoint (g n) c.elt

variable {D : L} {W : ι → L}

theorem HitTests.shrink (t : HitTests D W) (c : Clopen L) (p : ¬ D ≤ c.compl) :
    ∃ i, W i ≤ c.elt := by
  by_contra k
  exact p ((t.below _).mpr (fun i d => k ⟨i,c.isCompl'.le_left_iff.mpr d.symm⟩))

theorem HitTests.inside (t : HitTests D W) (n : D ≠ ⊥)
    (c : Clopen L) (p : D ≤ c.elt) : ∃ i, W i ≤ c.elt :=
  t.shrink c (fun q => n (bot_unique (c.isCompl'.disjoint p q)))

namespace PartitionSum
variable {f : ℕ → Clopen L} {a : Clopen L}

/-- A point of the gap here can be replaced by any nonempty region. -/
structure Misses (f : ℕ → Clopen L) (a : Clopen L) (D : L) : Prop where
  ne : D ≠ ⊥
  le : D ≤ a.elt
  avoids : ∀ n, D ≤ (f n).compl

theorem failure (h : PartitionSum f a) :
    ¬ RegionsCover f a ↔ ∃ D, Misses f a D := by
  refine ⟨fun p => ?_,?_⟩
  · by_contra k
    apply p
    intro Y
    refine ⟨fun e i => e.trans (show aᶜ ≤ (f i)ᶜ from
      compl_le_compl_iff_le.mpr (h.lub.1 (Set.mem_range_self _))),fun z => ?_⟩
    apply a.isCompl'.le_right_iff.mpr
    rw [disjoint_iff]
    exact Classical.byContradiction (fun n => k ⟨_,n,inf_le_right,
      fun i => inf_le_left.trans (z i)⟩)
  rintro ⟨D,m⟩ c
  exact m.ne (bot_unique (a.isCompl'.disjoint m.le ((c _).mpr m.avoids)))

theorem Misses.mono {E : L} (m : Misses f a D) (u : E ≤ D) (n : E ≠ ⊥) :
    Misses f a E :=
  ⟨n,u.trans m.le,fun j => u.trans (m.avoids j)⟩

def row (f : ℕ → Clopen L) (V : L) : Set ℕ := {n | ¬ Disjoint (f n).elt V}

theorem row_subset {c : Clopen L} {V : L} (e : V ≤ c.elt) {S : Set ℕ}
    (k : ∀ j ∉ S, f j ≤ cᶜ) : row f V ⊆ S := by
  intro j h
  exact Classical.byContradiction fun z => h (c.isCompl'.disjoint.symm.mono (k j z) e)

theorem rows_infinite (h : PartitionSum f a) (m : Misses f a D)
    (t : HitTests D W) (i : ι) : (row f (W i)).Infinite := by
  classical
  apply Set.infinite_iff_exists_gt.mpr
  intro j
  by_contra k
  let g := fun n => if j < n then (f n).elt else ⊥
  have dis (n) : Disjoint (g n) (W i) := by
    unfold g
    split_ifs with e
    · exact Classical.byContradiction (fun r => k ⟨n,r,e⟩)
    exact disjoint_bot_left
  obtain ⟨c,l,d⟩ := t.separate i g dis
  obtain ⟨n,e,r⟩ := frequently h.lub m.le m.avoids c
    (fun w => (t.below _).mp le_rfl i (w.mono_right l)) (j+1)
  exact r (by simpa only [g, ite_eq_left (show j < n from e)] using d n)

/-- Every two-colouring has a monochromatic row. -/
theorem rows_decide (h : PartitionSum f a) (m : Misses f a D)
    (t : HitTests D W) (S : Set ℕ) :
    ∃ i, row f (W i) ⊆ S ∨ row f (W i) ⊆ Sᶜ := by
  obtain ⟨c,u,v⟩ := h.separate S
  by_cases p : D ≤ c.compl
  · obtain ⟨i,l⟩ := t.inside m.ne cᶜ p
    refine ⟨i,Or.inr (row_subset (c := cᶜ) l (fun j e => ?_))⟩
    rw [compl_compl]
    exact u j (not_not.mp e)
  obtain ⟨i,l⟩ := t.shrink c p
  exact ⟨i,Or.inl (row_subset l v)⟩

end PartitionSum
end Order
