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

This file builds the basic predicate `IsCozero` and the closure lemma needed
for §4.2 (Lemma 4.27): `Coz` is closed under countable σ-joins.

Closure under finite meets and the full `Coz L` σ-frame instance are
TODO — they require additional structural lemmas about `≺≺σ` (notably
"completely below interpolates" under DC).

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
  refine ⟨fun _ => ⊥, fun n => ?_, ?_⟩
  · -- `⊥ ≺≺σ ⊥` via the constant ⊥-sequence (each step is ⊥ ≺σ ⊥, trivially).
    refine ⟨fun _ => ⊥, rfl, fun _ => ?_, fun _ => le_refl _⟩
    exact ⟨⊤, by simp, by simp⟩
  · simp

/-- Closure under countable σ-joins: a σSup of cozero elements is cozero. -/
theorem σSup {f : ℕ → α} (hf : ∀ n, IsCozero (f n)) :
    IsCozero (SigmaCompleteLattice.σSup f) := by
  classical
  -- For each n, pick a cozero witness `g n : ℕ → α` with f n = σSup_k g n k and g n k ≺≺σ f n.
  choose g hCB hEq using hf
  -- Reindex via Nat.unpair to get an ℕ-indexed family covering σSup f.
  refine ⟨fun n => g n.unpair.1 n.unpair.2, fun n => ?_, ?_⟩
  · -- `g n.unpair.1 n.unpair.2 ≺≺σ f n.unpair.1 ≤ σSup f`. CompletelyBelow is
    -- monotone in the right argument by inlining its definition.
    obtain ⟨z, hz0, hstep, hbnd⟩ := hCB n.unpair.1 n.unpair.2
    exact ⟨z, hz0, hstep,
      fun k => (hbnd k).trans (SigmaCompleteLattice.le_σSup f n.unpair.1)⟩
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
