/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.PartitionSum

/-! # From all Boolean subjoins to a genuine partition

If a nonempty residue is missed, each test for its chosen subpiece
meets infinitely many terms. A simultaneous splitting gives a subfamily
without a join, since the subpiece would lie on both sides of that join.
-/

open LocaleLean.Integration

namespace Order
variable {L : Type*} [Coframe L]
namespace PartitionSum
variable {f : ℕ → Clopen L} {a : Clopen L}

/-- A test meeting a missed part meets terms arbitrarily far out. -/
theorem frequently (l : IsLUB (Set.range f) a) {D : L} (u : D ≤ a.elt)
    (z : ∀ i, D ≤ (f i).compl) (W : Clopen L) (w : ¬ Disjoint D W.elt) (n : ℕ) :
    ∃ j ≥ n, ¬ Disjoint (f j).elt W.elt := by
  by_contra k
  let b := (before f n)ᶜ ⊓ W
  have v : a ≤ bᶜ := by
    apply l.2
    rintro _ ⟨j,rfl⟩
    apply le_compl_iff_le_compl.mpr
    by_cases t : j < n
    · have s := (before_le (f := f) n).mp le_rfl j t
      exact inf_le_left.trans (compl_le_compl_iff_le.mpr s)
    have r : Disjoint (f j).elt W.elt :=
      Classical.byContradiction (fun g => k ⟨j,le_of_not_gt t,g⟩)
    exact inf_le_right.trans (show W.elt ≤ (f j).compl from
      (f j).isCompl'.le_right_iff.mpr r.symm)
  have d : D ≤ (before f n).compl := by
    clear v k b
    induction n with
    | zero => exact le_top
    | succ i ih => exact le_inf ih (z i)
  exact w (disjoint_iff.mpr (bot_unique (b.isCompl'.disjoint
    (show D ⊓ W.elt ≤ b.elt from le_inf (inf_le_left.trans d) inf_le_right)
    (inf_le_left.trans (u.trans v)))))

/-- Intrinsic recognition of the disjoint countable covers. -/
theorem cover (tests : CountableHitTests L) (h : PartitionSum f a) : RegionsCover f a := by
  intro Y
  refine ⟨fun e i => e.trans (show aᶜ ≤ (f i)ᶜ from
    compl_le_compl_iff_le.mpr (h.lub.1 (Set.mem_range_self _))),fun z => ?_⟩
  apply a.isCompl'.le_right_iff.mpr
  rw [disjoint_iff]
  by_contra k
  obtain ⟨D,u,n,W,test⟩ := tests _ k
  have r (i j : ℕ) : ∃ t ≥ j, ¬ Disjoint (f t).elt (W i).elt :=
    frequently h.lub (u.trans inf_le_right) (fun m => u.trans (inf_le_left.trans (z m)))
      (W i) ((test D).mp le_rfl i) j
  obtain ⟨S,p⟩ := split_infinite_rows _ r
  obtain ⟨v,l,m⟩ := h.separate S
  have g : D ≤ v.elt := by
    apply (test _).mpr
    intro i b
    obtain ⟨j,jS,t⟩ := (p i).1
    exact t (b.mono_left (l j jS))
  have e : D ≤ v.compl := by
    apply (test _).mpr
    intro i b
    obtain ⟨j,jS,t⟩ := (p i).2
    exact t (b.mono_left (m j jS))
  exact n (bot_unique (v.isCompl'.disjoint g e))

theorem iff_cover (tests : CountableHitTests L) :
    PartitionSum f a ↔ Pairwise (fun i j => Disjoint (f i) (f j)) ∧ RegionsCover f a :=
  ⟨fun h => ⟨h.pair,h.cover tests⟩,fun h => h.2.partition h.1⟩

/-- An explicit obstruction to the existence of all subjoins. -/
theorem missing_join (tests : CountableHitTests L)
    (p : Pairwise (fun i j => Disjoint (f i) (f j))) (l : IsLUB (Set.range f) a)
    {D : L} (n : D ≠ ⊥) (u : D ≤ a.elt) (z : ∀ i, D ≤ (f i).compl) :
    ∃ S : Set ℕ, ¬ ∃ v, IsLUB (f '' S) v := by
  by_contra k
  have t : PartitionSum f a :=
    ⟨p,l,fun S => Classical.byContradiction fun h => k ⟨S,h⟩⟩
  exact n (bot_unique (a.isCompl'.disjoint u ((t.cover tests _).mpr z)))

end PartitionSum
end Order
