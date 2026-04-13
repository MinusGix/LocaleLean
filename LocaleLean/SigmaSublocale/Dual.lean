/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LocaleLean.SigmaSublocale

/-!
# `SigmaSublocale α` dual as a σ-frame

`SigmaSublocale α` is a `CompleteLattice` and satisfies the coframe law
`sup_sInf` (Prop 3.7). Its order dual `(SigmaSublocale α)ᵒᵈ` therefore satisfies
the frame law: arbitrary meets distribute over joins in the dual, which in
particular yields the σ-frame distributivity `x ⊓ σSup f ≤ σSup (x ⊓ f ·)`.

We register the σ-frame instance on the dual. With this instance, the universal
property of `CongruenceFrame α` gives (via `lift`) a σ-frame hom

  `CongruenceFrame α →σ (SigmaSublocale α)ᵒᵈ`

sending `∇_a ↦ closedSub a` and `Δ_a ↦ openSub a`, realizing Manuell's
Theorem 2.51 bridge.

## Design

Mathlib provides `CompleteLattice αᵒᵈ` whenever `α : CompleteLattice`; from that
we inherit `Lattice` and `BoundedOrder` on the dual. We supply `σSup` directly
as `OrderDual.toDual ∘ sInf ∘ range`.
-/

universe u

namespace SigmaSublocale

variable {α : Type u} [SigmaFrame α]

/-- σ-joins on `(SigmaSublocale α)ᵒᵈ` come from arbitrary meets on
`SigmaSublocale α`: `σSup f = toDual (sInf (range (ofDual ∘ f)))`. -/
noncomputable instance : SigmaCompleteLattice (SigmaSublocale α)ᵒᵈ where
  σSup f :=
    OrderDual.toDual
      (InfSet.sInf (Set.range (fun i => OrderDual.ofDual (f i))))
  le_σSup f i := by
    change InfSet.sInf _ ≤ OrderDual.ofDual (f i)
    exact sInf_le (Set.mem_range_self i)
  σSup_le f x h := by
    change OrderDual.ofDual x ≤ InfSet.sInf _
    refine le_sInf ?_
    rintro y ⟨i, rfl⟩
    exact h i

/-- The σ-frame law on the dual is the coframe law `le_sup_sInf` on the original. -/
noncomputable instance : SigmaFrame (SigmaSublocale α)ᵒᵈ where
  inf_σSup_le x f := by
    -- Dual goal: `x ⊓ σSup f ≤ σSup (x ⊓ f ·)`.
    -- Translate: on the original, this is
    -- `sInf (range (x ⊔ f ·)) ≤ x ⊔ sInf (range (ofDual ∘ f))`,
    -- i.e., `sInf ((x ⊔ ·) '' S) ≤ x ⊔ sInf S` with `S := range (ofDual ∘ f)`.
    change
      InfSet.sInf (Set.range (fun i => OrderDual.ofDual (x ⊓ f i))) ≤
        OrderDual.ofDual x ⊔
          InfSet.sInf (Set.range (fun i => OrderDual.ofDual (f i)))
    -- `ofDual (x ⊓ f i) = ofDual x ⊔ ofDual (f i)` (meet in dual = join in original).
    set S : Set (SigmaSublocale α) :=
      Set.range (fun i => OrderDual.ofDual (f i)) with hS
    have himage :
        Set.range (fun i => OrderDual.ofDual (x ⊓ f i)) =
          Set.image (OrderDual.ofDual x ⊔ ·) S := by
      ext y
      constructor
      · rintro ⟨i, rfl⟩; exact ⟨OrderDual.ofDual (f i), ⟨i, rfl⟩, rfl⟩
      · rintro ⟨z, ⟨i, rfl⟩, rfl⟩; exact ⟨i, rfl⟩
    rw [himage]
    exact le_sup_sInf (OrderDual.ofDual x) S

end SigmaSublocale
