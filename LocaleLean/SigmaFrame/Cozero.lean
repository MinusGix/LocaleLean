/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LocaleLean.SigmaFrame.Regular

/-!
# Manuell §1.7 — Cozero elements

An element `a` of a (σ-)frame is *cozero* if it is a countable σ-join of
elements completely below it.

```text
IsCozero a ↔ ∃ f : ℕ → α, (∀ n, f n ≺≺σ a) ∧ a = σSup f
```

Manuell observes (§1.7) that the cozero elements form a completely regular
sub-σ-frame `Coz L` of `L`, and that `Coz` is a functor with left adjoint
`ℌ` (the σ-ideal functor). The adjunction induces an equivalence between
completely regular Lindelöf frames and completely regular σ-frames.

This file builds the basic predicate `IsCozero` and the closure lemmas
making `Coz L` a sub-σ-frame: closed under `⊥`, `⊤`, finite meets, and
countable σ-joins.

## References

* Manuell, *Congruence frames of frames and κ-frames*, §1.7.
-/

universe u

variable {α : Type u}

open SigmaFrame  -- for `≺≺σ`

/-- An element `a : α` is *cozero* if it is a countable σ-join of elements
completely below it. -/
def IsCozero [SigmaFrame α] (a : α) : Prop :=
  ∃ f : ℕ → α, (∀ n, CompletelyBelow (f n) a) ∧
    a = SigmaCompleteLattice.σSup f

namespace IsCozero

variable [SigmaFrame α]

/-- `⊥` is cozero (with the constant family at `⊥`). -/
theorem bot : IsCozero (⊥ : α) := by
  refine ⟨fun _ => ⊥, fun _ => CompletelyBelow.bot, ?_⟩
  simp

/-- `⊤` is cozero (with the constant family at `⊤`). -/
theorem top : IsCozero (⊤ : α) := by
  refine ⟨fun _ => ⊤, fun _ => CompletelyBelow.self_top, ?_⟩
  exact le_antisymm (SigmaCompleteLattice.le_σSup (fun _ => (⊤ : α)) 0) le_top

/-- Closure under binary meets: `a ⊓ b` is cozero whenever `a` and `b` are. -/
theorem inf {a b : α} (ha : IsCozero a) (hb : IsCozero b) :
    IsCozero (a ⊓ b) := by
  obtain ⟨f, hf, hfsup⟩ := ha
  obtain ⟨g, hg, hgsup⟩ := hb
  refine ⟨fun n => f n.unpair.1 ⊓ g n.unpair.2, ?_, ?_⟩
  · intro n
    exact (hf n.unpair.1).inf_congr (hg n.unpair.2)
  · apply le_antisymm
    · -- a ⊓ b ≤ σSup_m (f m.1 ⊓ g m.2): use σ-distributivity twice + reindex.
      rw [hfsup, hgsup, SigmaFrame.σSup_inf_eq]
      refine SigmaCompleteLattice.σSup_le _ _ (fun n => ?_)
      rw [SigmaFrame.inf_σSup_eq]
      refine SigmaCompleteLattice.σSup_le _ _ (fun k => ?_)
      have hpair : (Nat.pair n k).unpair = (n, k) := Nat.unpair_pair n k
      have := SigmaCompleteLattice.le_σSup
        (fun m : ℕ => f m.unpair.1 ⊓ g m.unpair.2) (Nat.pair n k)
      rw [hpair] at this; exact this
    · refine SigmaCompleteLattice.σSup_le _ _ (fun n => ?_)
      have h1 : f n.unpair.1 ≤ a :=
        hfsup ▸ SigmaCompleteLattice.le_σSup _ _
      have h2 : g n.unpair.2 ≤ b :=
        hgsup ▸ SigmaCompleteLattice.le_σSup _ _
      exact inf_le_inf h1 h2

/-- Closure under countable σ-joins: a σSup of cozero elements is cozero. -/
theorem σSup {f : ℕ → α} (hf : ∀ n, IsCozero (f n)) :
    IsCozero (SigmaCompleteLattice.σSup f) := by
  classical
  -- For each n, pick a cozero witness `g n : ℕ → α` with f n = σSup_k g n k and g n k ≺≺σ f n.
  choose g hCB hEq using hf
  -- Reindex via Nat.unpair to get an ℕ-indexed family covering σSup f.
  refine ⟨fun n => g n.unpair.1 n.unpair.2, fun n => ?_, ?_⟩
  · exact (hCB n.unpair.1 n.unpair.2).le_of_le_right
      (SigmaCompleteLattice.le_σSup f n.unpair.1)
  · -- `σSup f = σSup_n (g n.unpair.1 n.unpair.2)`.
    apply le_antisymm
    · refine SigmaCompleteLattice.σSup_le _ _ (fun n => ?_)
      rw [hEq n]
      refine SigmaCompleteLattice.σSup_le _ _ (fun k => ?_)
      have hpair : (Nat.pair n k).unpair = (n, k) := Nat.unpair_pair n k
      have := SigmaCompleteLattice.le_σSup
        (fun m : ℕ => g m.unpair.1 m.unpair.2) (Nat.pair n k)
      rw [hpair] at this
      exact this
    · refine SigmaCompleteLattice.σSup_le _ _ (fun n => ?_)
      have h1 : g n.unpair.1 n.unpair.2 ≤ f n.unpair.1 := by
        rw [hEq n.unpair.1]
        exact SigmaCompleteLattice.le_σSup _ n.unpair.2
      exact h1.trans (SigmaCompleteLattice.le_σSup f n.unpair.1)

end IsCozero

/-- The set of cozero elements of `α`. -/
def Coz (α : Type u) [SigmaFrame α] : Set α := {a | IsCozero a}

@[simp] theorem mem_Coz [SigmaFrame α] {a : α} : a ∈ Coz α ↔ IsCozero a := Iff.rfl
