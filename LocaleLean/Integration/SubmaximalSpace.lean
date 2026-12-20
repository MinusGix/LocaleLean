/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
module

public import LocaleLean.Integration.CrowdedRecursion
public import Mathlib.Topology.Separation.Hausdorff
public import Mathlib.Topology.Clopen
public import Mathlib.Topology.LocallyClosed

/-! # A countable zero-dimensional crowded submaximal space

The clopens are generated locally by finite patterns of binary tests.
Every set meeting every cell infinitely often is open. Cofinite sets
are examples. Consequently every dense set is open and every subset
is locally closed.
-/

@[expose] public section

noncomputable section
namespace CrowdedBits
open Cardinal LimitOpens.Independent
variable {A : Family}

/-- The pattern at n on the coordinates F. -/
def patch (A : Family) (n : ℕ) (F : Set Index) := cell A F (fun i => n ∈ A i)

theorem center (A : Family) (n : ℕ) (F : Set Index) : n ∈ patch A n F :=
  fun _ _ => Iff.rfl

@[instance_reducible] def topology (A : Family) : TopologicalSpace ℕ where
  IsOpen U := ∀ n ∈ U, ∃ F : Set Index, F.Finite ∧ patch A n F ⊆ U
  isOpen_univ n _ := ⟨∅,Set.finite_empty,Set.subset_univ _⟩
  isOpen_inter _ _ h k n m := by
    obtain ⟨F,f,s⟩ := h n m.1
    obtain ⟨G,g,t⟩ := k n m.2
    exact ⟨F ∪ G,f.union g,fun _ a => ⟨s fun i u => a i (.inl u),t fun i v => a i (.inr v)⟩⟩
  isOpen_sUnion _ h := by
    rintro n ⟨U,m,a⟩
    obtain ⟨F,f,s⟩ := h U m n a
    exact ⟨F,f,s.trans (Set.subset_sUnion_of_mem m)⟩

theorem clopen_cell (A : Family) {F : Set Index} (f : F.Finite) (p : Index → Prop) :
    @IsClopen ℕ (topology A) (cell A F p) := by
  let t := topology A
  constructor
  · refine ⟨?_⟩
    intro n a
    exact ⟨F,f,fun _ k m => a (fun i t => (k i t).symm.trans (m i t))⟩
  exact fun _ a => ⟨F,f,fun _ k i t => (k i t).trans (a i t)⟩

theorem bits_open (q : ∀ S, Settled A S) {S : Set ℕ} (h : Large A S) :
    @IsOpen ℕ (topology A) S := by
  intro n m
  obtain ⟨i,b,t⟩ := q S h n m
  exact ⟨{i},Set.finite_singleton _,fun _ k => t ((k i (Set.mem_singleton _)).mpr b)⟩

theorem cofinite_open (a : Large A Set.univ) (q : ∀ S, Settled A S)
    {D : Set ℕ} (d : D.Finite) : @IsOpen ℕ (topology A) Dᶜ :=
  bits_open q fun F f p => Set.Infinite.mono (by rintro _ ⟨⟨m,_⟩,n⟩; exact ⟨m,n⟩)
    ((a F f p).sdiff d)

theorem hausdorff (a : Large A Set.univ) (q : ∀ S, Settled A S) :
    @T2Space ℕ (topology A) := by
  let t := topology A
  refine ⟨?_⟩
  intro x y n
  obtain ⟨F,f,k⟩ := cofinite_open a q (Set.finite_singleton y) x n
  have c : @IsClopen ℕ (topology A) (patch A x F) := clopen_cell A f _
  exact ⟨_,_,c.2,c.1.isOpen_compl,center _ _ _,fun t => k t rfl,disjoint_compl_right⟩

theorem crowded (a : Large A Set.univ) (x : ℕ) : ¬ @IsOpen ℕ (topology A) {x} := by
  intro h
  obtain ⟨F,f,k⟩ := h x (Set.mem_singleton _)
  exact a _ f _ ((Set.finite_singleton x).subset (Set.inter_subset_left.trans k))

theorem locally_closed (a : Large A Set.univ) (q : ∀ S, Settled A S) (S : Set ℕ) :
    @IsLocallyClosed ℕ (topology A) S := by
  let t := topology A
  let V := interior Sᶜ
  have big : Large A (S ∪ V) := by
    intro F f p
    by_cases g : (cell A F p ∩ S).Infinite
    · apply g.mono
      rintro _ ⟨m,n⟩
      exact ⟨m,Or.inl n⟩
    have d := Set.not_infinite.mp g
    have b : cell A F p ∩ (cell A F p ∩ S)ᶜ ⊆ V :=
      interior_maximal (fun _ h z => h.2 ⟨h.1,z⟩)
        ((clopen_cell A f p).2.inter (cofinite_open a q d))
    apply ((a F f p).sdiff d).mono
    rintro _ ⟨⟨m,_⟩,n⟩
    exact ⟨m,Or.inr (b ⟨m,n⟩)⟩
  refine ⟨S ∪ V,Vᶜ,bits_open q big,isOpen_interior.isClosed_compl,?_⟩
  exact Set.Subset.antisymm (fun _ h => ⟨Or.inl h,fun k => (interior_subset k) h⟩)
    (fun _ h => h.1.resolve_right h.2)

theorem space : ∃ t : TopologicalSpace ℕ, @T2Space ℕ t ∧
    (∀ x : ℕ, ¬ @IsOpen ℕ t {x}) ∧
    (∀ S : Set ℕ, @IsLocallyClosed ℕ t S) ∧
    ∀ U : Set ℕ, @IsOpen ℕ t U → ∀ x ∈ U,
      ∃ V, @IsClopen ℕ t V ∧ x ∈ V ∧ V ⊆ U := by
  obtain ⟨B,a,q⟩ := family
  refine ⟨topology B,hausdorff a q,crowded a,locally_closed a q,?_⟩
  intro U u x m
  obtain ⟨F,f,h⟩ := u x m
  exact ⟨_,clopen_cell B f _,center _ _ _,h⟩

end CrowdedBits
end
