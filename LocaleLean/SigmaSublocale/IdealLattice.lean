/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.SigmaSublocale.Reconstruction

/-! # Lattice operations on the reconstruction, using only the piece order -/

namespace Order.BoundedJoinIdeal
variable {P : Type*} [PartialOrder P]

/-- Intersections of intrinsic ideals are intrinsic ideals. -/
def meet (S : Set (BoundedJoinIdeal P)) : BoundedJoinIdeal P :=
  ⟨{p | ∀ I ∈ S, p ∈ I.val},
    fun _ _ le h I hi => I.property.1 le (h I hi),
    fun T sub p lub I hi => I.property.2 T (fun _ h => sub h I hi) p lub⟩

instance : CompleteLattice (BoundedJoinIdeal P) := by
  letI : InfSet (BoundedJoinIdeal P) := ⟨meet⟩
  exact completeLatticeOfInf _ fun S =>
    ⟨fun I hi _ hp => hp I hi, fun _ le _ hp I hi => le hi hp⟩

@[simp] theorem mem_sInf (S : Set (BoundedJoinIdeal P)) (p : P) :
    p ∈ (sInf S).val ↔ ∀ I ∈ S, p ∈ I.val := Iff.rfl

theorem mem_sSup (S : Set (BoundedJoinIdeal P)) (p : P) :
    p ∈ (sSup S).val ↔ ∀ I : BoundedJoinIdeal P, (∀ J ∈ S, J.val ⊆ I.val) → p ∈ I.val :=
  ⟨fun h _ hi => (show (sSup S).val ⊆ _ from sSup_le hi) h,
    fun h => h _ fun _ hj => le_sSup hj⟩

/-- Canonical mark of a piece in the reconstruction. -/
def principal (p : P) : BoundedJoinIdeal P :=
  ⟨Set.Iic p, fun _ _ le h => le.trans h, fun _ sub _ lub => lub.2 sub⟩

@[simp] theorem principal_le_iff {p : P} {I : BoundedJoinIdeal P} :
    principal p ≤ I ↔ p ∈ I.val := ⟨fun le => le le_rfl, fun h _ le => I.property.1 le h⟩

@[simp] theorem mem_inf {p : P} {I J : BoundedJoinIdeal P} :
    p ∈ (I ⊓ J).val ↔ p ∈ I.val ∧ p ∈ J.val := by
  rw [← principal_le_iff, le_inf_iff, principal_le_iff, principal_le_iff]

@[simp] theorem mem_top (p : P) : p ∈ (⊤ : BoundedJoinIdeal P).val := principal_le_iff.mp le_top

theorem mem_bot_iff (p : P) : p ∈ (⊥ : BoundedJoinIdeal P).val ↔ ∀ q, p ≤ q := by
  refine ⟨fun h q => (show ⊥ ≤ principal q from bot_le) h,
    fun le => (⊥ : BoundedJoinIdeal P).property.2 ∅ (Set.empty_subset _) p ?_⟩
  exact ⟨by simp, fun q _ => le q⟩

end Order.BoundedJoinIdeal
