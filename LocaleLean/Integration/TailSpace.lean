/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.TailAtoms
import Mathlib.Topology.Compactification.OnePoint.Basic

/-! # Regions of the tail chain as ordinary closed sets

The order is the closed-set lattice of the one-point compactification
of discrete ℕ. Ordinary points are isolated. The additional point is
forced exactly when the ordinary support is infinite.
-/

open scoped ENNReal
open SigmaValuation SigmaCompleteLattice
namespace TailOpens
noncomputable section
open SigmaSublocale (kernel openSub closedSub)

open TopologicalSpace

def point : OnePoint ℕ → Region := OnePoint.rec (C := fun _ => Region) star dot

theorem point_le {A B : Region} :
    A ≤ B ↔ ∀ x, point x ≤ A → point x ≤ B := by
  refine ⟨fun l _ h => h.trans l,fun h => le_iff.mpr ⟨fun i => h i,h OnePoint.infty⟩⟩

def support (A : Region) : Closeds (OnePoint ℕ) where
  carrier := {x | point x ≤ A}
  isClosed' := by
    let S := {x | point x ≤ A}
    by_cases h : OnePoint.infty ∈ S
    · exact (OnePoint.isClosed_iff_of_mem h).mpr (isClosed_discrete _)
    refine (OnePoint.isClosed_iff_of_notMem h).mpr ⟨isClosed_discrete _,?_⟩
    obtain ⟨n,l⟩ := missing_iff.mp h
    apply isCompact_iff_finite.mpr
    exact (Set.finite_Iio n).subset fun i m =>
      (dot_initial i n).mp ((show dot i ≤ A from m).trans l)

def span (S : Closeds (OnePoint ℕ)) : Region := ⨆ x : S, point x

theorem span_le {S : Closeds (OnePoint ℕ)} {A : Region} :
    span S ≤ A ↔ S ≤ support A :=
  ⟨fun l x m => (le_iSup (fun y : S => point y) ⟨x,m⟩).trans l,
    fun h => iSup_le fun x => h x.property⟩

theorem support_span (S : Closeds (OnePoint ℕ)) : support (span S) = S := by
  refine le_antisymm ?_ (span_le.mp le_rfl)
  intro x h
  induction x using OnePoint.rec with
  | infty =>
    by_contra miss
    obtain ⟨n,l⟩ := (isCompact_iff_finite.mp
      ((OnePoint.isClosed_iff_of_notMem miss).mp S.isClosed).2).bddAbove
    have k : span S ≤ initial (n+1) := by
      apply span_le.mpr
      intro y m
      induction y using OnePoint.rec with
      | infty => exact (miss m).elim
      | coe i => exact (dot_initial i _).mpr (Nat.lt_succ_of_le (l m))
    exact star_initial _ ((show star ≤ span S from h).trans k)
  | coe i =>
    by_contra miss
    obtain ⟨Z,c⟩ := complemented i
    have k : span S ≤ Z := by
      apply span_le.mpr
      intro y m
      apply c.le_right_iff.mpr
      induction y using OnePoint.rec with
      | infty => exact star_atom.disjoint_of_ne (dot_atom i) fun e => star_miss i e.le
      | coe j =>
        exact (dot_atom j).disjoint_of_ne (dot_atom i) fun e =>
          miss ((dot_le_dot.mp e.le) ▸ m)
    exact (dot_atom i).ne_bot (c.disjoint.eq_bot_of_le ((show dot i ≤ span S from h).trans k))

def closedSets : Region ≃o Closeds (OnePoint ℕ) where
  toFun := support
  invFun := span
  left_inv A := le_antisymm (span_le.mpr le_rfl)
    (point_le.mpr fun x m => (span_le.mp (le_refl (span (support A)))) (show x ∈ support A from m))
  right_inv := support_span
  map_rel_iff' := point_le.symm

end
end TailOpens
