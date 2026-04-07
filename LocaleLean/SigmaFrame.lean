/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import Mathlib.Order.OmegaCompletePartialOrder
import Mathlib.Order.CompleteBooleanAlgebra

/-!
# Sigma-frames

A *σ-frame* is a bounded lattice with countable joins (i.e. suprema of ascending ℕ-indexed
sequences) satisfying the σ-distributive law:

  `x ⊓ ωSup c = ωSup (x ⊓ c ·)`

for ascending chains `c`. This is the countable analogue of `Order.Frame`, which requires
distributivity over arbitrary joins.

Following Simpson (MRS, Section 2), a lattice is *σ-complete* if ascending sequences
`(xᵢ)ᵢ : ℕ → L` with `xᵢ ≤ xᵢ₊₁` have suprema. This suffices for all countable joins
because any countable family can be made ascending by taking partial suprema.

## Main definitions

* `SigmaCompleteLattice` — a bounded lattice with suprema of ascending chains
* `SigmaFrame` — a σ-complete lattice with the σ-distributive law

## References

* [A. Simpson, *Measure, Randomness, and Sublocales*][simpson2011]
* [J. Picado and A. Pultr, *Frames and Locales*][picadopultr2012]
-/

open OmegaCompletePartialOrder (Chain)

universe u

/-- A σ-complete lattice is a lattice with top, bottom, and suprema of ascending
ℕ-indexed chains.

This extends `OmegaCompletePartialOrder` (which only requires a partial order) by
additionally requiring lattice structure with top and bottom. -/
class SigmaCompleteLattice (α : Type u) extends Lattice α, BoundedOrder α,
    OmegaCompletePartialOrder α

namespace SigmaCompleteLattice
variable {α : Type u} [SigmaCompleteLattice α]

/-- Given an element `x` and an ascending chain `c`, the chain `i ↦ x ⊓ c i` is ascending. -/
def infChain (x : α) (c : Chain α) : Chain α :=
  ⟨fun i => x ⊓ c i, fun _ _ h => inf_le_inf_left x (c.monotone h)⟩

@[simp]
theorem infChain_coe (x : α) (c : Chain α) (i : ℕ) :
    (infChain x c) i = x ⊓ c i := by
  unfold infChain
  rfl

end SigmaCompleteLattice

/-- A σ-frame is a σ-complete lattice satisfying the σ-distributive law:
finite meets distribute over countable joins (ascending chain suprema).

This is the countable analogue of `Order.Frame`. -/
class SigmaFrame (α : Type u) extends SigmaCompleteLattice α where
  /-- The σ-distributive law: `x ⊓ ωSup c ≤ ωSup (i ↦ x ⊓ c i)`. -/
  inf_ωSup_le (x : α) (c : Chain α) :
    x ⊓ ωSup c ≤ ωSup (SigmaCompleteLattice.infChain x c)

namespace SigmaFrame
variable {α : Type u} [SigmaFrame α]

/-- The σ-distributive law as an equality. The ≥ direction follows from monotonicity. -/
theorem inf_ωSup_eq (x : α) (c : Chain α) :
    x ⊓ OmegaCompletePartialOrder.ωSup c =
    OmegaCompletePartialOrder.ωSup (SigmaCompleteLattice.infChain x c) := by
  apply le_antisymm
  · exact inf_ωSup_le x c
  · apply OmegaCompletePartialOrder.ωSup_le
    intro i
    simp only [SigmaCompleteLattice.infChain_coe]
    exact inf_le_inf_left x (OmegaCompletePartialOrder.le_ωSup c i)

end SigmaFrame

/-- Every `CompleteLattice` gives rise to a `SigmaCompleteLattice`. -/
instance (priority := 100) CompleteLattice.toSigmaCompleteLattice
    {α : Type u} [CompleteLattice α] : SigmaCompleteLattice α where
  ωSup c := ⨆ i, c i
  le_ωSup c i := le_iSup (fun i => c i) i
  ωSup_le _ _ h := iSup_le h

/-- Every `Order.Frame` is a `SigmaFrame`. -/
instance (priority := 100) Order.Frame.toSigmaFrame {α : Type u} [Order.Frame α] :
    SigmaFrame α where
  inf_ωSup_le x c := by
    -- Goal: x ⊓ ⨆ i, c i ≤ ⨆ i, (infChain x c) i
    -- We need to connect ⨆ i, (infChain x c) i with ⨆ i, x ⊓ c i
    -- SigmaCompleteLattice.ωSup doesn't unfold directly, use conversion
    change x ⊓ (⨆ i, c i) ≤ (⨆ i, (SigmaCompleteLattice.infChain x c) i)
    simp only [SigmaCompleteLattice.infChain_coe, inf_iSup_eq, le_refl]
