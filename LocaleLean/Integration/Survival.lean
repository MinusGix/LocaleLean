/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.TestCongruence

/-! # Which questions survive a change of observations?

For a candidate set S of surviving questions define the separative
preorder. The comparison a ≤ b means that b is dense below a among
the survivors. The selection axiom requires a common surviving
refinement under countably many such dense questions.
-/

namespace Order
variable {P : Type*} [PartialOrder P] {S : Set P} {a b c d e f : P}

def DenseBelow (S : Set P) (a b : P) :=
  ∀ x ∈ S, x ≤ a → ∃ y ∈ S, y ≤ x ∧ y ≤ b

def SameTests (S : Set P) (a b : P) := DenseBelow S a b ∧ DenseBelow S b a

structure Survival (S : Set P) : Prop where
  upper : IsUpperSet S
  bot : ∀ a, IsBot a → a ∉ S
  prime : ∀ a b c, IsLUB {a,b} c → c ∈ S → a ∈ S ∨ b ∈ S
  meet : ∀ a ∈ S, ∀ (f : ℕ → P) b, IsGLB (Set.range f) b →
    (∀ i, DenseBelow S a (f i)) → ∃ c ∈ S, c ≤ a ∧ c ≤ b

theorem DenseBelow.of_le (l : a ≤ b) : DenseBelow S a b :=
  fun x k r => ⟨x,k,le_rfl,r.trans l⟩

theorem DenseBelow.trans (l : DenseBelow S a b) (k : DenseBelow S b c) :
    DenseBelow S a c := by
  intro x m r
  obtain ⟨y,t,h,j⟩ := l x m r
  obtain ⟨z,v,n,p⟩ := k y t j
  exact ⟨z,v,n.trans h,p⟩

theorem DenseBelow.down (l : DenseBelow S a b) (k : c ≤ a) : DenseBelow S c b :=
  (DenseBelow.of_le k).trans l

theorem DenseBelow.up (l : DenseBelow S a b) (k : b ≤ c) : DenseBelow S a c :=
  l.trans (DenseBelow.of_le k)

theorem same_equiv (S : Set P) : Equivalence (SameTests S) :=
  ⟨fun _ => ⟨DenseBelow.of_le le_rfl,DenseBelow.of_le le_rfl⟩,fun h => h.symm,
    fun h k => ⟨h.1.trans k.1,k.2.trans h.2⟩⟩

namespace Survival
variable (h : Survival S)
include h

theorem bottom_iff (z : IsBot b) : SameTests S a b ↔ a ∉ S := by
  constructor
  · intro k m
    obtain ⟨x,f,_,l⟩ := k.1 a m le_rfl
    exact h.bot b z (h.upper l f)
  intro k
  exact ⟨fun _ m l => (k (h.upper l m)).elim,DenseBelow.of_le (z _)⟩

theorem dense_meet {s t : ℕ → P} (k : ∀ i, DenseBelow S (s i) (t i))
    (l : IsGLB (Set.range s) a) (m : IsGLB (Set.range t) b) :
    DenseBelow S a b :=
  fun x p r => h.meet x p _ _ m fun i =>
    (k i).down (r.trans (l.1 (Set.mem_range_self i)))

theorem congruence
    (split : ∀ a b c : P, IsLUB {a,b} c → ∀ x ∈ S, x ≤ c →
      ∃ y ∈ S, y ≤ x ∧ (y ≤ a ∨ y ≤ b)) :
    TestCongruence (SameTests S) := by
  have j {a b c d e f : P} (m : DenseBelow S a b) (n : DenseBelow S c d)
      (l : IsLUB {a,c} e) (t : IsLUB {b,d} f) : DenseBelow S e f := by
    intro x k r
    obtain ⟨y,p,u,v⟩ := split _ _ _ l x k r
    have w : DenseBelow S y f :=
      v.elim (fun i => (m.down i).up (t.1 (Set.mem_insert _ _)))
        (fun i => (n.down i).up (t.1 (Set.mem_insert_of_mem _ rfl)))
    obtain ⟨z,g,i,b'⟩ := w y p le_rfl
    exact ⟨z,g,i.trans u,b'⟩
  exact ⟨same_equiv _,fun k r l t => ⟨j k.1 r.1 l t,j k.2 r.2 t l⟩,
    fun k l t => ⟨h.dense_meet (fun i => (k i).1) l t,
      h.dense_meet (fun i => (k i).2) t l⟩⟩

end Survival
end Order
