/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.SigmaSublocale.KernelPresentation
import LocaleLean.Congruence.BooleanParts
import LocaleLean.Regularity

/-! # Closed hulls from the order of clear congruences

Compare two entries by testing subentries of the first which have
a common upper bound with the second. On a fitted σ-frame, with the
second entry a principal clear, this tests containment in its closed
hull. No law, countability or principality hypothesis is used.
-/

namespace Order

/-- Test containment in the closure represented by b, using only
the order of the supplied entries. -/
def ClosureBelow {P : Type*} [PartialOrder P] (a b : P) : Prop :=
  ∀ x ≤ a, ∀ y ≥ b, x ≤ y → x ≤ b

theorem ClosureBelow.map {P Q : Type*} [PartialOrder P] [PartialOrder Q]
    (e : P ≃o Q) {a b : P} (h : ClosureBelow a b) : ClosureBelow (e a) (e b) :=
  fun _ l _ r k => e.symm_apply_le.mp
    (h _ (e.symm_apply_le.mpr l) _ (e.le_symm_apply.mpr r) (e.symm.monotone k))

theorem ClosureBelow.map_iff {P Q : Type*} [PartialOrder P] [PartialOrder Q]
    (e : P ≃o Q) (a b : P) : ClosureBelow (e a) (e b) ↔ ClosureBelow a b := by
  refine ⟨fun h => ?_,map e⟩
  simpa only [OrderIso.symm_apply_apply] using h.map e.symm

end Order

open Order
namespace SigmaSublocale
variable {X Y : Type*} [SigmaFrame X] [SigmaFrame Y]
local notation "L" => SigmaSublocale X

/-- All clear congruences in sublocale inclusion order. -/
abbrev ClearOrder (X : Type*) [SigmaFrame X] := ↥(Set.range (clearCongr (α := X)))

namespace ClearOrder

def entry (I : SigmaIdeal X) : ClearOrder X := ⟨_,I,rfl⟩

def principal (v : X) : ClearOrder X := entry (SigmaIdeal.principal v)

theorem zero (I : SigmaIdeal X) (u : X) : clearCongr I ≤ closedSub u ↔ u ∈ I :=
  ⟨fun h => (clearCongr_rel_bot _ _).mp (h _ _ ((closed_zero _ _).mpr le_rfl)),
    fun l => (clearCongr_le_generalizedClosed _).trans (generalizedClosed_le_closedSub l)⟩

/-- Two clears with separated closed hulls have a common clear upper bound. -/
theorem separated {I J : SigmaIdeal X} {u v : X} (a : u ∈ I) (b : v ∈ J) (s : u ⊔ v = ⊤) :
    entry I ≤ entry (I ⊓ J) := by
  have t (x : X) : x ∈ I ↔ x ⊓ v ∈ I ⊓ J := by
    refine ⟨fun l => SigmaIdeal.mem_inf.mpr
      ⟨I.down_closed inf_le_left l,J.down_closed inf_le_right b⟩,fun l => ?_⟩
    exact I.down_closed (show x ≤ u ⊔ x ⊓ v by
      rw [sup_inf_left,s,inf_top_eq]
      exact le_sup_right) (I.sup_mem a (SigmaIdeal.mem_inf.mp l).1)
  intro x y h z
  rw [t,t,inf_assoc,inf_assoc]
  exact h (z ⊓ v)

/-- Inside a common clear upper bound, a principal clear agrees
with the restriction to its closed hull. -/
theorem restrict {I : SigmaIdeal X} {v : X} (l : principal v ≤ entry I) :
    closedSub v ⊓ clearCongr I = (principal v).val := by
  have m {x : X} (h : x ∈ I) : x ≤ v :=
    (clearCongr_rel_bot _ _).mp (l _ _ ((clearCongr_rel_bot _ _).mpr h))
  refine le_antisymm ?_ (le_inf ((zero _ _).mpr le_rfl) l)
  intro x y e
  rw [closedSub_inf_rel]
  have t (z d : X) :
      (z ⊔ v) ⊓ d ∈ I ↔ v ⊓ d ∈ I ∧ z ⊓ d ≤ v := by
    rw [inf_sup_right]
    refine ⟨fun h => ⟨I.down_closed le_sup_right h,le_sup_left.trans (m h)⟩,?_⟩
    exact fun h => I.sup_mem (I.down_closed (le_inf h.2 inf_le_right) h.1) h.1
  intro d
  rw [t,t]
  exact and_congr_right fun _ => e d

theorem closure (fit : IsFitted X) (A : ClearOrder X) (v : X) :
    ClosureBelow A (principal v) ↔ A.val ≤ closedSub v := by
  constructor
  · intro h
    apply fit
    intro u b
    have s := closedSub_le_openSub_iff.mp b
    apply (openSub_isCompl_closedSub u).le_left_iff.mpr
    rw [disjoint_iff]
    apply bot_unique
    apply le_of_all_clear_le
    intro I l
    have w := (zero _ _).mp (l.trans inf_le_right)
    have z := SigmaIdeal.self_mem_principal v
    have p : principal v ≤ entry (I ⊓ SigmaIdeal.principal v) := by
      rw [inf_comm]
      exact separated z w ((sup_comm _ _).trans s)
    have k := h (entry I) (l.trans inf_le_left) _ p (separated w z s)
    have g : clearCongr I ≤ openSub u := le_trans k ((zero _ _).mpr le_rfl |>.trans b)
    exact (openSub_isCompl_closedSub u).disjoint g (l.trans inf_le_right)
  intro m x d y a c
  obtain ⟨_,I,rfl⟩ := y
  change x.val ≤ (principal v).val
  rw [← restrict (I := I) a]
  exact le_inf (le_trans d m) c

theorem compare (fit : IsFitted X) (u v : X) :
    ClosureBelow (principal u) (principal v) ↔ v ≤ u :=
  (closure fit _ _).trans (zero _ _)

end ClearOrder
end SigmaSublocale
