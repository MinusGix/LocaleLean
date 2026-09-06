/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.Clopen
import Mathlib.Topology.Sets.Opens
import Mathlib.Topology.Clopen

/-! # Topological clopens as complemented opens -/
namespace LocaleLean.Integration.Clopen
open TopologicalSpace
variable {α : Type*} [TopologicalSpace α]

/-- A topologically clopen set gives a complemented element of the frame of opens. -/
def ofIsClopen (s : Set α) (hs : IsClopen s) : Clopen (Opens α) where
  elt := ⟨s, hs.isOpen⟩
  compl := ⟨sᶜ, hs.compl.isOpen⟩
  isCompl' := by
    apply isCompl_iff.mpr
    constructor
    · apply disjoint_iff.mpr
      ext x
      simp
    · apply codisjoint_iff.mpr
      ext x
      simp

@[simp] theorem mem_ofIsClopen (s : Set α) (hs : IsClopen s) (x : α) :
    x ∈ (ofIsClopen s hs).elt ↔ x ∈ s := Iff.rfl

end LocaleLean.Integration.Clopen
