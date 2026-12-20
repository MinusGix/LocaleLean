/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.SigmaSublocale.Observable
import LocaleLean.SigmaSublocale.IdealLattice

/-! # Testing candidate observables on a poset of pieces

All conditions are order comparisons, ideal membership and operations in
the proposed σ-frame of tests. Local joins can be checked one piece at a time.
-/

open SigmaCompleteLattice Order Order.BoundedJoinIdeal

namespace Observable
variable {X P : Type*} [SigmaFrame X] [PartialOrder P]

/-- A completely order-based version of the presentation test for a
piece order. The bottom clause works even without an OrderBot instance. -/
structure PieceTests (t : X → BoundedJoinIdeal P) : Prop where
  bot : ∀ p, p ∈ (t ⊥).val → ∀ q, p ≤ q
  top : ∀ p, p ∈ (t ⊤).val
  inf : ∀ a b p, p ∈ (t (a ⊓ b)).val ↔ p ∈ (t a).val ∧ p ∈ (t b).val
  cover : ∀ (f : ℕ → X) (p q : P),
    (∀ i r, r ≤ p → r ∈ (t (f i)).val → r ≤ q) → p ∈ (t (σSup f)).val → p ≤ q
  separate : ∀ (I : BoundedJoinIdeal P) p,
    (∀ a, I.val ⊆ (t a).val → p ∈ (t a).val) → p ∈ I.val
  witness : ∀ u : X, u ≠ ⊤ → ∃ p : P, (¬ ∀ q, p ≤ q) ∧
    ∀ v : X, (∀ a : X, a ⊓ v ≤ u → a ≤ u) → p ∈ (t v).val

variable {t : X → BoundedJoinIdeal P}

theorem Presentation.pieceTests (h : Presentation t) : PieceTests t where
  bot p := by rw [h.bot]; exact (mem_bot_iff p).mp
  top p := by rw [h.top]; exact mem_top p
  inf a b p := by rw [h.inf, mem_inf]
  cover f p q bounds hp := by
    have le : principal p ⊓ t (σSup f) ≤ principal q := by
      rw [h.join]
      refine iSup_le fun i r hr => ?_
      obtain ⟨le, mem⟩ := mem_inf.mp hr
      exact bounds i r le mem
    exact le (mem_inf.mpr ⟨le_rfl, hp⟩)
  separate I p mem := principal_le_iff.mp
    (h.dense _ _ fun a le => principal_le_iff.mpr (mem a le))
  witness u hu := by
    obtain ⟨J, ne, sub⟩ := h.witness (SigmaIdeal.principal u) (fun e => hu (top_unique e))
    obtain ⟨p, hp, miss⟩ : ∃ p ∈ J.val, p ∉ (⊥ : BoundedJoinIdeal P).val := by
      by_contra! bad
      exact ne (bot_unique bad)
    exact ⟨p, fun le => miss ((mem_bot_iff _).mpr le), fun v hv => sub v hv hp⟩

/-- Bounded joins are only needed to turn the local upper-bound test into
an equality of ideals. Principality reduces the witnesses to single opens. -/
theorem PieceTests.presentation (h : PieceTests t)
    (bounded : ∀ S : Set P, ∀ p : P, p ∈ upperBounds S → ∃ q, IsLUB S q)
    (principals : SigmaFrame.HasPrincipalIdeals X) : Presentation t := by
  have infs (a b) : t (a ⊓ b) = t a ⊓ t b :=
    Subtype.ext (Set.ext fun p => (h.inf _ _ p).trans mem_inf.symm)
  have mono : Monotone t := by
    intro a b le
    exact inf_eq_left.mp ((infs a b).symm.trans (congrArg t (inf_eq_left.mpr le)))
  refine ⟨⟨bot_unique (fun p hp => (mem_bot_iff p).mpr (h.bot p hp)),
    top_unique (fun p _ => h.top p), infs, ?_⟩, ?_, (witnesses_iff principals).mpr ?_⟩
  · intro I f
    let J := ⨆ i, I ⊓ t (f i)
    refine le_antisymm ?_ (iSup_le fun i => inf_le_inf_left _ (mono (le_σSup f i)))
    intro p hp
    obtain ⟨pi, pt⟩ := mem_inf.mp hp
    let R := {r : P | r ≤ p ∧ r ∈ J.val}
    obtain ⟨q, lub⟩ := bounded R p fun _ hr => hr.1
    have mem := J.property.2 R (fun _ hr => hr.2) q lub
    refine J.property.1 (h.cover f p q ?_ pt) mem
    exact fun i r le hr => lub.1 ⟨le,
      (le_iSup (fun j => I ⊓ t (f j)) i) (mem_inf.mpr ⟨I.property.1 le pi, hr⟩)⟩
  · exact fun I J le p hp => h.separate I p fun a ha => le a ha hp
  intro u hu
  obtain ⟨p, ne, hp⟩ := h.witness u hu
  exact ⟨principal p, fun e => ne ((mem_bot_iff _).mp (by rw [← e]; exact le_rfl)),
    fun v hv => principal_le_iff.mpr (hp v hv)⟩

end Observable
