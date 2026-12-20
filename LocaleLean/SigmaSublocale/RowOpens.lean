/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Congruence.CountableCover
import Mathlib.Data.Nat.Pairing

/-! # Countably many disjoint copies of a σ-locale -/

/-- A type synonym for the σ-frame with coordinatewise operations. -/
def RowOpens (X : Type*) := ℕ → X

namespace RowOpens
open SigmaCompleteLattice
variable {X : Type*} [SigmaFrame X]

instance : SigmaFrame (RowOpens X) where
  toLattice := inferInstanceAs (Lattice (ℕ → X))
  toBoundedOrder := inferInstanceAs (BoundedOrder (ℕ → X))
  σSup f := fun n => σSup fun i => f i n
  le_σSup f i n := le_σSup (fun j => f j n) i
  σSup_le _ _ h n := σSup_le _ _ fun i => h i n
  inf_σSup_le x f n := SigmaFrame.inf_σSup_le (x n) (fun j => f j n)

def diagonal : X →σ RowOpens X where
  toFun x := fun _ => x
  map_bot' := rfl
  map_top' := rfl
  map_inf' _ _ := rfl
  map_σSup' _ := rfl

def eval (n : ℕ) : RowOpens X →σ X where
  toFun a := a n
  map_bot' := rfl
  map_top' := rfl
  map_inf' _ _ := rfl
  map_σSup' _ := rfl

def single (i : ℕ) (a : X) : RowOpens X := fun j => if j = i then a else ⊥

theorem single_le {i : ℕ} {x : X} {a : RowOpens X} : single i x ≤ a ↔ x ≤ a i := by
  refine ⟨fun h => by simpa [single] using h i,fun h j => ?_⟩
  by_cases eq : j = i
  · simpa [eq,single] using h
  simp [single,eq]

theorem basis (b : SigmaFrame.HasCountableBasis X) :
    SigmaFrame.HasCountableBasis (RowOpens X) := by
  obtain ⟨B,h⟩ := b
  let C (i : ℕ) := single i.unpair.1 (B i.unpair.2)
  refine ⟨C,fun a b le j => h _ _ fun i hi => ?_⟩
  simpa only [C,Nat.unpair_pair,single_le] using
    (le (Nat.pair j i)) (by simpa only [C,Nat.unpair_pair,single_le])

end RowOpens
