/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.CategoryCover

/-! # A path meeting many requirements with countably many choices

The states may have any size. Each state has a sequence of successors,
among which each individual requirement can be satisfied. Then one
path eventually attends to each of fewer than cov(meagre) requirements.
-/

open Cardinal Set TopologicalSpace PiNat
noncomputable section
namespace CategoryCover
local notation "P" => (ℕ → ℕ)

variable {α : Type*} (a : α) (next : α → ℕ → α)

def run (x : P) : ℕ → α := Nat.rec a (fun n s => next s (x n))

theorem run_eq {n : ℕ} {x y : P} (m : y ∈ cylinder x n) :
    run a next y n = run a next x n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change next (run a next y n) (y n) = next (run a next x n) (x n)
    rw [ih (cylinder_anti x n.le_succ m),mem_cylinder_iff.mp m n n.lt_succ_self]

theorem path {ι : Type} (size : #ι < number) (R : ι → α → Prop)
    (h : ∀ i s, ∃ n, R i (next s n)) :
    ∃ x : P, ∀ i, ∃ n, R i (run a next x n) := by
  let U := fun i => {x : P | ∃ n, R i (run a next x n)}
  have o (i) : IsOpen (U i) := by
    apply isOpen_iff_forall_mem_open.mpr
    rintro x ⟨n,k⟩
    refine ⟨cylinder x n,?_,isOpen_cylinder _ _ _,self_mem_cylinder _ _⟩
    exact fun y t => ⟨n,by rw [run_eq a next t]; exact k⟩
  refine satisfy size o fun i => dense _ (fun x n => ?_)
  obtain ⟨k,t⟩ := h i (run a next x n)
  let y := Function.update x n k
  have l : y ∈ cylinder x n := update_mem_cylinder _ _ _
  refine ⟨y,l,n+1,?_⟩
  change R i (next (run a next y n) (y n))
  rw [run_eq a next l,show y n = k from Function.update_self _ _ _]
  exact t

open PartitionCardinal

theorem le_reaping : number ≤ reapingNumber := by
  obtain ⟨F,⟨k,m⟩,e⟩ := attains_monochrome
  rw [← e]
  by_contra! b
  let U := fun s : F => {x : P | ∃ i ∈ s.val, ∃ j ∈ s.val, x i = 0 ∧ x j = 1}
  have o (s) : IsOpen (U s) := by
    apply isOpen_iff_forall_mem_open.mpr
    rintro x ⟨i,l,j,r,a,c⟩
    refine ⟨cylinder x (max i j + 1),fun y t => ?_,isOpen_cylinder _ _ _,self_mem_cylinder _ _⟩
    exact ⟨i,l,j,r,(mem_cylinder_iff.mp t i (Nat.lt_succ_of_le (le_max_left _ _))).trans a,
      (mem_cylinder_iff.mp t j (Nat.lt_succ_of_le (le_max_right _ _))).trans c⟩
  have d (s) : Dense (U s) := by
    apply dense
    intro x n
    obtain ⟨i,l,t⟩ := (k _ s.property).exists_gt n
    obtain ⟨j,r,w⟩ := (k _ s.property).exists_gt i
    let y := Function.update (Function.update x i 0) j 1
    refine ⟨y,mem_cylinder_iff.mpr ?_,i,l,j,r,?_,Function.update_self _ _ _⟩
    · intro u v
      simp [y,(v.trans t).ne,((v.trans t).trans w).ne]
    simp [y,w.ne]
  obtain ⟨x,r⟩ := satisfy b o d
  obtain ⟨s,l,z⟩ := m {i | x i = 0}
  obtain ⟨i,a,j,c,g,w⟩ := r ⟨s,l⟩
  exact z.elim (fun t => one_ne_zero (w.symm.trans (t c))) (fun t => t a g)

end CategoryCover
end
