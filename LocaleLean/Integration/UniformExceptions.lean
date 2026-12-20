/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.MarkingCompactness

/-! # Turning elementwise finite exceptions into a uniform finite set -/

open Order LocaleLean.Integration
noncomputable section
namespace Order
variable {L M : Type*} [Coframe L] [Coframe M] {A B : L} {F : L → M}
open IntervalWitness
namespace Markings
variable {D E : Set (Clopen M)} {x y : Clopen M}
variable (b : ComplementedBasis L) (a : CountableMeetsAt (⊥ : L)) (s : PartitionSound L)
  (m : IsCoframeMap F)
variable {ι : Type*} (w : VanishingTests L)

theorem LocalFamily.test {c : ι → Clopen M} (l : LocalFamily m D) (I : Set ι) :
    LocalFamily m {x | ∀ i ∈ I, x ⊓ c i ∈ D} := by
  refine ⟨fun i _ => ?_,fun t u i p => ?_,fun t r i p => ?_,fun h d x r i p => ?_⟩
  · rw [show (⊥ : Clopen M) ⊓ c i = ⊥ from bot_unique inf_le_left]
    exact l.zero
  · rw [inf_right_comm]
    exact l.restrict (t i p) u
  · rw [inf_sup_right]
    exact l.join (t i p) (r i p)
  · apply l.assemble h d
    intro j
    rw [inf_right_comm]
    exact r j i p

include b a s w in
theorem uniform (v : D ∈ Markings L M) (u : E ∈ Markings L M) (inc : D ⊆ E)
    (c : ι → Clopen M) (t : ∀ x ∈ E, {i | x ⊓ c i ∉ D}.Finite) :
    {i | ∃ x ∈ E, x ⊓ c i ∉ D}.Finite := by
  classical
  let I := {i | ∃ x ∈ E, x ⊓ c i ∉ D}
  by_contra n
  have : Infinite ↥I := Set.infinite_coe_iff.mpr n
  let f := (Infinite.natEmbedding ↥I).trans (Function.Embedding.subtype _)
  let H (n : ℕ) := {x | ∀ j ∈ Set.Ioi n, x ⊓ c (f j) ∈ D}
  have d : Monotone H := fun _ _ l _ y j k => y j (lt_of_le_of_lt l k)
  have p : E ⊆ ⋃ n, H n := by
    intro x h
    have a' : {j | x ⊓ c (f j) ∉ D}.Finite := (t x h).preimage f.injective.injOn
    obtain ⟨m,k⟩ := a'.bddAbove
    exact Set.mem_iUnion.mpr ⟨m,fun j l => Classical.byContradiction fun z =>
      (not_le_of_gt l) (k z)⟩
  obtain ⟨A,r,e,rfl⟩ := v
  let q := coframe le_top e
  have l := local_of_marking b a s q (show decisions e ∈ Markings L M from ⟨_,r,e,rfl⟩)
    Set.Subset.rfl
  obtain ⟨m,k⟩ := compact_local b a s w q u inc H
    (fun i => l.test q (c := c ∘ f) (Set.Ioi i)) d.directed_le p
  have y : f (m+1) ∈ I := ((Infinite.natEmbedding ↥I) (m+1)).property
  obtain ⟨x,h,z⟩ := y
  exact z (k h _ (Nat.lt_succ_self m))

end Markings
end Order
end
