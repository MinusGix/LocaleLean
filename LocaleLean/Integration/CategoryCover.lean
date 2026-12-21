/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.ReapingNumber
import Mathlib.Topology.MetricSpace.PiNat
import Mathlib.Topology.Baire.CompleteMetrizable

/-! # The covering number of the meagre ideal

Use the equivalent definition by dense open subsets of Baire space.
A family of fewer than this many dense open requirements has a solution.
-/

open Cardinal Set TopologicalSpace PiNat
noncomputable section
namespace CategoryCover
local notation "P" => (ℕ → ℕ)

def Obstruction (U : Set (Set P)) :=
  (∀ A ∈ U, IsOpen A ∧ Dense A) ∧ ¬ (⋂₀ U).Nonempty

def number := sInf {κ : Cardinal.{0} | ∃ U, Obstruction U ∧ #U = κ}

theorem bound {U} (h : Obstruction U) : number ≤ #U :=
  csInf_le (OrderBot.bddBelow _) ⟨U,h,rfl⟩

theorem some_cylinder {U : Set P} (o : IsOpen U) {x : P} (k : x ∈ U) :
    ∃ n, cylinder x n ⊆ U := by
  obtain ⟨_,⟨y,n,rfl⟩,a,b⟩ := (isTopologicalBasis_cylinders fun _ => ℕ).isOpen_iff.mp o x k
  exact ⟨n,(mem_cylinder_iff_eq.mp a).symm ▸ b⟩

theorem dense (U : Set P)
    (k : ∀ x n, ∃ y ∈ cylinder x n, y ∈ U) : Dense U := by
  apply dense_iff_inter_open.mpr
  rintro A o ⟨x,h⟩
  obtain ⟨n,l⟩ := some_cylinder o h
  obtain ⟨y,b,t⟩ := k x n
  exact ⟨y,l b,t⟩

theorem attains : ∃ U, Obstruction U ∧ #U = number := by
  apply csInf_mem (s := {κ : Cardinal.{0} | ∃ U, Obstruction U ∧ #U = κ})
  refine ⟨_,range (fun x : P => ({x} : Set P)ᶜ),⟨?_,?_⟩,rfl⟩
  · rintro _ ⟨x,rfl⟩
    refine ⟨isClosed_singleton.isOpen_compl,dense _ fun y n =>
      ⟨_,update_mem_cylinder y n (x n + 1),fun h => ?_⟩⟩
    have e : Function.update y n (x n + 1) = x := h
    exact (Nat.succ_ne_self (x n)) (by simpa using congrFun e n)
  rintro ⟨x,h⟩
  exact mem_sInter.mp h _ (mem_range_self x) (mem_singleton x)

theorem uncountable : ℵ₀ < number := by
  obtain ⟨U,⟨k,n⟩,e⟩ := attains
  rw [← e]
  by_contra! l
  exact n (dense_sInter_of_isOpen (fun _ h => (k _ h).1)
    (le_aleph0_iff_set_countable.mp l) (fun _ h => (k _ h).2)).nonempty

theorem satisfy {ι : Type} (size : #ι < number) {U : ι → Set P}
    (o : ∀ i, IsOpen (U i)) (d : ∀ i, Dense (U i)) :
    ∃ x, ∀ i, x ∈ U i := by
  by_contra h
  have k : Obstruction (range U) := by
    refine ⟨?_,?_⟩
    · rintro _ ⟨i,rfl⟩
      exact ⟨o i,d i⟩
    rintro ⟨x,m⟩
    exact h ⟨x,fun i => mem_sInter.mp m _ (mem_range_self i)⟩
  exact size.not_ge ((bound k).trans mk_range_le)

end CategoryCover
end
