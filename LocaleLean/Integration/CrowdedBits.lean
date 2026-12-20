/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
module

public import LocaleLean.Integration.IndependentRows

/-! # A countable set and a continuum of independent binary tests

Each finite pattern occurs infinitely often. If S meets every pattern
infinitely often, a fresh countable family of tests can be restricted
to S and made to cover it without losing independence.
-/

@[expose] public section

noncomputable section
namespace CrowdedBits
open Cardinal LimitOpens.Independent

abbrev Family := Index → Set ℕ

def cell (A : Family) (F : Set Index) (p : Index → Prop) :=
  {n : ℕ | ∀ i ∈ F, n ∈ A i ↔ p i}

def Large (A : Family) (S : Set ℕ) : Prop :=
  ∀ F : Set Index, F.Finite → ∀ p, (cell A F p ∩ S).Infinite

theorem cell_eq {A B : Family} {F : Set Index} (h : ∀ i ∈ F, A i = B i)
    (p : Index → Prop) : cell A F p = cell B F p := by
  ext n
  exact forall_congr' fun i => forall_congr' fun k => by rw [h i k]

abbrev Code := Finset ℕ × Finset (Finset ℕ) × ℕ

open Classical in
def initial : Family := fun i => {n |
  let a := (Denumerable.eqv Code).symm n
  a.1.filter (· ∈ i) ∈ a.2.1}

open Classical in
private theorem separate {F : Set Index} (f : F.Finite) :
    ∃ d : Finset ℕ, Set.InjOn (fun i : Index => d.filter (· ∈ i)) F := by
  classical
  have pick (z : Index × Index) : ∃ n : ℕ, (n ∈ z.1 ↔ n ∈ z.2) → z.1 = z.2 := by
    by_contra! h
    exact (h 0).2 (Set.ext fun n => (h n).1)
  choose k a using pick
  let b := (f.prod f).image k
  refine ⟨b.toFinset,?_⟩
  intro i u j v e
  have m : k (i,j) ∈ b.toFinset :=
    b.mem_toFinset.mpr (Set.mem_image_of_mem _ (show (i,j) ∈ F ×ˢ F from ⟨u,v⟩))
  have r : k (i,j) ∈ b.toFinset.filter (· ∈ i) ↔ k (i,j) ∈ b.toFinset.filter (· ∈ j) := by
    rw [show b.toFinset.filter (· ∈ i) = b.toFinset.filter (· ∈ j) from e]
  exact a (i,j) (by simpa only [Finset.mem_filter,m,true_and] using r)

theorem initial_large : Large initial Set.univ := by
  classical
  intro F f p
  obtain ⟨d,r⟩ := separate f
  let read (i : Index) := d.filter (· ∈ i)
  let t := (f.sep p).image read
  let e := Denumerable.eqv Code
  let k (n : ℕ) := e (d,t.toFinset,n)
  have l : Function.Injective k := fun i j h => (Prod.mk.inj (Prod.mk.inj (e.injective h)).2).2
  apply (Set.infinite_range_of_injective l).mono
  rintro _ ⟨n,rfl⟩
  refine ⟨fun i h => ?_,Set.mem_univ _⟩
  change (let a := e.symm (e (d,t.toFinset,n)); a.1.filter (· ∈ i) ∈ a.2.1) ↔ _
  rw [Equiv.symm_apply_apply]
  change read i ∈ t.toFinset ↔ p i
  rw [t.mem_toFinset]
  refine ⟨?_,fun z => Set.mem_image_of_mem _ ⟨h,z⟩⟩
  rintro ⟨j,⟨g,z⟩,b⟩
  exact r g h b ▸ z

open Classical in
def refineBits (A : Family) (S : Set ℕ) (e : ℕ ↪ Index) : Family :=
  fun i => if i ∈ Set.range e then (A i ∪ e ⁻¹' {i}) ∩ S else A i

theorem unchanged (A : Family) (S : Set ℕ) (e : ℕ ↪ Index) {i : Index}
    (h : i ∉ Set.range e) : refineBits A S e i = A i := by
  simp [refineBits,h]

theorem refined (A : Family) (S : Set ℕ) (e : ℕ ↪ Index) (n : ℕ) :
    refineBits A S e (e n) = (A (e n) ∪ e ⁻¹' {e n}) ∩ S := by
  simp only [refineBits,Set.mem_range_self,ite_true]

theorem still_large {A : Family} {S : Set ℕ} (h : Large A S) (e : ℕ ↪ Index) :
    Large (refineBits A S e) Set.univ := by
  intro F f p
  apply ((h F f p).sdiff (f.preimage e.injective.injOn)).mono
  rintro n ⟨⟨t,u⟩,w⟩
  refine ⟨fun i m => ?_,Set.mem_univ _⟩
  by_cases k : i ∈ Set.range e
  · have a : n ∉ e ⁻¹' {i} := fun b => w (show e n ∈ F by rw [show e n = i from b]; exact m)
    simpa only [refineBits,k,ite_true,Set.mem_inter_iff,Set.mem_union,a,or_false,u,and_true]
      using t i m
  rw [unchanged _ _ _ k]
  exact t i m

end CrowdedBits
end
