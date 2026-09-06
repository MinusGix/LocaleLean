/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.Order
import Mathlib.Order.Sublattice

/-! # Lattice closure of simple functions

On a common intersection partition, analytic minimum and maximum are computed
by taking the minimum and maximum of the rational coefficients. Consequently
simple functions form a sublattice of `AnC X`, and their positive parts,
negative parts, and absolute values are nonnegative simple functions.
-/

universe u
namespace LocaleLean.Integration
open Reals
variable {X : Type u} [SigmaFrame X]

namespace SimpleRep

/-- Minimum on the common intersection partition. -/
theorem eval_refineWith_min {s t : SimpleRep X}
    (hs : IsDisjointCover s) (ht : IsDisjointCover t) :
    eval (refineWith Min.min s t) = C.min s.eval t.eval := by
  have hp := isDisjointCover_refineWith Min.min hs ht
  apply eq_of_restrict_eq hp.2
  intro a ha
  obtain ⟨b, hb, ha⟩ := List.mem_flatMap.mp ha
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp ha
  rw [restrict_eval_of_mem hp.1 (List.mem_flatMap.mpr
    ⟨b, hb, List.mem_map.mpr ⟨c, hc, rfl⟩⟩) le_rfl,
    C.min_pullback, restrict_eval_of_mem hs.1 hb inf_le_left,
    restrict_eval_of_mem ht.1 hc inf_le_right, C.min_ofReal_ofReal]
  congr 1
  exact Rat.cast_min b.1 c.1

/-- Maximum on the common intersection partition. -/
theorem eval_refineWith_max {s t : SimpleRep X}
    (hs : IsDisjointCover s) (ht : IsDisjointCover t) :
    eval (refineWith Max.max s t) = C.max s.eval t.eval := by
  have hp := isDisjointCover_refineWith Max.max hs ht
  apply eq_of_restrict_eq hp.2
  intro a ha
  obtain ⟨b, hb, ha⟩ := List.mem_flatMap.mp ha
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp ha
  rw [restrict_eval_of_mem hp.1 (List.mem_flatMap.mpr
    ⟨b, hb, List.mem_map.mpr ⟨c, hc, rfl⟩⟩) le_rfl,
    C.max_pullback, restrict_eval_of_mem hs.1 hb inf_le_left,
    restrict_eval_of_mem ht.1 hc inf_le_right, C.max_ofReal_ofReal]
  congr 1
  exact Rat.cast_max b.1 c.1

end SimpleRep

namespace IsSimple

theorem min {f g : C X} (hf : IsSimple f) (hg : IsSimple g) : IsSimple (C.min f g) := by
  obtain ⟨s, hs, rfl⟩ := hf.exists_partition
  obtain ⟨t, ht, rfl⟩ := hg.exists_partition
  exact ⟨SimpleRep.refineWith Min.min s t, SimpleRep.eval_refineWith_min hs.1 ht.1⟩

theorem max {f g : C X} (hf : IsSimple f) (hg : IsSimple g) : IsSimple (C.max f g) := by
  obtain ⟨s, hs, rfl⟩ := hf.exists_partition
  obtain ⟨t, ht, rfl⟩ := hg.exists_partition
  exact ⟨SimpleRep.refineWith Max.max s t, SimpleRep.eval_refineWith_max hs.1 ht.1⟩

theorem posPart {f : C X} (hf : IsSimple f) : IsSimple (C.posPart f) :=
  hf.max IsSimple.zero

theorem negPart {f : C X} (hf : IsSimple f) : IsSimple (C.negPart f) :=
  hf.neg.max IsSimple.zero

theorem abs {f : C X} (hf : IsSimple f) : IsSimple (C.abs f) := hf.max hf.neg

end IsSimple

/-- Simple functions form a sublattice in the analytic order. -/
def simpleSublattice (X : Type u) [SigmaFrame X] : Sublattice (AnC X) where
  carrier := {f | IsSimple f.toC}
  supClosed' := fun _ hf _ hg => hf.max hg
  infClosed' := fun _ hf _ hg => hf.min hg

@[simp] theorem mem_simpleSublattice (f : AnC X) :
    f ∈ simpleSublattice X ↔ IsSimple f.toC := Iff.rfl

namespace IsNonnegSimple

theorem min {f g : C X} (hf : IsNonnegSimple f) (hg : IsNonnegSimple g) :
    IsNonnegSimple (C.min f g) :=
  (isNonnegSimple_iff _).mpr ⟨hf.isSimple.min hg.isSimple,
    C.AnLE'.le_min ((isNonnegSimple_iff _).mp hf).2 ((isNonnegSimple_iff _).mp hg).2⟩

theorem max {f g : C X} (hf : IsNonnegSimple f) (hg : IsNonnegSimple g) :
    IsNonnegSimple (C.max f g) :=
  (isNonnegSimple_iff _).mpr ⟨hf.isSimple.max hg.isSimple,
    ((isNonnegSimple_iff _).mp hf).2.trans (C.max_AnLE'_left f g)⟩

end IsNonnegSimple

/-- Positive parts of arbitrary simple functions belong to the simple integral's domain. -/
theorem IsSimple.isNonnegSimple_posPart {f : C X} (hf : IsSimple f) :
    IsNonnegSimple (C.posPart f) :=
  (isNonnegSimple_iff _).mpr ⟨hf.posPart, C.AnLE'_zero_posPart f⟩

/-- Negative parts use the nonnegative convention `max (-f) 0`. -/
theorem IsSimple.isNonnegSimple_negPart {f : C X} (hf : IsSimple f) :
    IsNonnegSimple (C.negPart f) :=
  (isNonnegSimple_iff _).mpr ⟨hf.negPart, C.AnLE'_zero_negPart f⟩

theorem IsSimple.isNonnegSimple_abs {f : C X} (hf : IsSimple f) :
    IsNonnegSimple (C.abs f) :=
  (isNonnegSimple_iff _).mpr ⟨hf.abs, C.ofReal_zero_AnLE'_abs f⟩

end LocaleLean.Integration
