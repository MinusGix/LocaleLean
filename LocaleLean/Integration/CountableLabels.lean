/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.CountableCoordinates

/-! # The countable labels form a partition up to countable changes

The ambiguous old points lie in a single countable subset. Reassigning
them arbitrarily yields a genuine partition with the same reconstruction.
-/

noncomputable section
namespace CountableRemainder
open Order BoundedJoinIdeal AtomFamily
variable {α ι L : Type*} [Coframe L] {r V : ι → L} {A B : L}
  (b : ComplementedBasis L) (a : ∀ i, IsAtom (r i))
  (f : Independent r) (s : Singles r V) (e : Small α ≃o ↥(zeros r))

def EqualOffCountable (C G : ι → Set α) :=
  ∃ D : Set α, D.Countable ∧ ∀ x ∉ D, ∀ i, x ∈ C i ↔ x ∈ G i

def fibers (u : α → ι) (i : ι) := u ⁻¹' {i}

theorem equal_closed {C G : ι → Set α} (h : EqualOffCountable C G) :
    {z : Set α × Set ι | ∀ i ∉ z.2, (z.1 ∩ C i).Countable} =
      {z : Set α × Set ι | ∀ i ∉ z.2, (z.1 ∩ G i).Countable} := by
  obtain ⟨D,k,t⟩ := h
  refine Set.ext fun z => ⟨fun l i n => ((l i n).union k).mono fun x m => ?_,
    fun l i n => ((l i n).union k).mono fun x m => ?_⟩
  · exact or_iff_not_imp_right.mpr fun v => ⟨m.1,(t x v i).mpr m.2⟩
  exact or_iff_not_imp_right.mpr fun v => ⟨m.1,(t x v i).mp m.2⟩

include b a f s

theorem outside : ((⋃ i, cells e V i)ᶜ).Countable := by
  obtain ⟨A,t⟩ := (possible b a f s e (⋃ i, cells e V i)ᶜ ∅).mpr (by
    intro i _
    refine Set.countable_empty.mono fun x k => ?_
    exact (k.1 (Set.mem_iUnion.mpr ⟨i,k.2⟩)).elim)
  obtain ⟨u,v⟩ := Prod.mk.inj t
  rw [← u]
  exact countable_old e fun i k => (v.le (show i ∈ present r A from k) : i ∈ (∅ : Set ι))

theorem overlap {i j : ι} (n : i ≠ j) : (cells e V i ∩ cells e V j).Countable := by
  exact (possible b a f s e (cells e V i) {i}).mp
    ⟨V i,Prod.ext rfl (s i).2⟩ j (fun k => n (Eq.symm k))

theorem partition [Countable ι] [Nonempty ι] :
    ∃ u : α → ι, EqualOffCountable (cells e V) (fibers u) := by
  classical
  let u (x : α) := if h : ∃ i, x ∈ cells e V i then h.choose else Classical.arbitrary ι
  have pick (x) (h : ∃ i, x ∈ cells e V i) : x ∈ cells e V (u x) := by
    simp only [u,dite_eq_left h]
    exact h.choose_spec
  let bad := ⋃ i, ⋃ j : ι, ⋃ (_ : i ≠ j), (cells e V i ∩ cells e V j)
  have k : bad.Countable :=
    Set.countable_iUnion fun _ => Set.countable_iUnion fun _ =>
      Set.countable_iUnion fun n => overlap b a f s e n
  refine ⟨u,_,(outside b a f s e).union k,fun x n i => ?_⟩
  have m : ∃ j, x ∈ cells e V j := Set.mem_iUnion.mp (by_contra fun w => n (Or.inl w))
  change x ∈ cells e V i ↔ u x = i
  refine ⟨fun t => by_contra fun l => n (Or.inr ?_),fun t => t ▸ pick x m⟩
  exact Set.mem_iUnion.mpr ⟨u x,Set.mem_iUnion.mpr ⟨i,
    Set.mem_iUnion.mpr ⟨l,pick x m,t⟩⟩⟩

theorem classification [Countable ι] [Nonempty ι] :
    ∃ u : α → ι, ∃ F : L ≃o ClosedPairs (fibers u),
      ∀ A, (F A).val = coordinates e A := by
  obtain ⟨u,t⟩ := partition b a f s e
  exact ⟨u,(closed b a f s e).trans (Set.orderIsoOfEq _ _ (equal_closed t)),fun _ => rfl⟩

end CountableRemainder
end
