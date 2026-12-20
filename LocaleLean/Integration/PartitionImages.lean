/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.PartitionMaps

/-! # It suffices to preserve the full supremum of each partition -/

open LocaleLean.Integration

namespace Order
variable {L : Type*} [Coframe L]
variable {C : Type*} [BooleanAlgebra C]
variable {D : Type*} [BooleanAlgebra D] {g : BoundedLatticeHom C D}
  {f : ℕ → C} {a : C}

/-- Separation descends automatically along Boolean maps. Hence only
the full supremum has to be checked in the target algebra. -/
theorem PartitionSum.image (h : PartitionSum f a)
    (l : IsLUB (Set.range (g ∘ f)) (g a)) : PartitionSum (g ∘ f) (g a) := by
  refine ⟨fun i j n => (h.pair n).map g,l,fun S => ?_⟩
  obtain ⟨v,s,t⟩ := h.separate S
  refine ⟨g a ⊓ g v,?_,fun b k => ?_⟩
  · rintro _ ⟨i,m,rfl⟩
    exact le_inf (l.1 (Set.mem_range_self i)) (OrderHomClass.mono g (s i m))
  have u : g a ≤ b ⊔ (g v)ᶜ := by
    apply l.2
    rintro _ ⟨j,rfl⟩
    by_cases m : j ∈ S
    · exact le_sup_of_le_left (k ⟨j,m,rfl⟩)
    rw [← map_compl']
    exact le_sup_of_le_right (OrderHomClass.mono g (t j m))
  exact isCompl_compl.inf_left_le_of_le_sup_right u

/-- The purely order-theoretic test on a Boolean map. -/
theorem partitions_iff_lub : PreservesPartitions g ↔
    ∀ f a, PartitionSum f a → IsLUB (Set.range (g ∘ f)) (g a) :=
  ⟨fun h _ _ k => (h k).lub,fun h f a k => k.image (h f a k)⟩

/-- For a sound target it is enough to check the Boolean supremum of
the actual partitions of the source. -/
theorem covers_iff_lub {K : Type*} [Coframe K] (t : PartitionSound K)
    {k : BoundedLatticeHom (Clopen L) (Clopen K)} :
    RespectsCovers k ↔ ∀ f a, Pairwise (fun i j => Disjoint (f i) (f j)) →
      RegionsCover f a → IsLUB (Set.range (k ∘ f)) (k a) :=
  ⟨fun h _ _ p g => (h _ _ p g).lub,fun h f a p g =>
    t ((g.partition p).image (h f a p g))⟩

end Order
