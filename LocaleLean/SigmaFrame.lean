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

/-- The constant chain at a value. -/
def constChain (x : α) : Chain α :=
  ⟨fun _ => x, fun _ _ _ => le_refl x⟩

@[simp]
theorem constChain_coe (x : α) (i : ℕ) : (constChain x) i = x := rfl

/-- ωSup of the bottom chain is ⊥. -/
theorem ωSup_bot : OmegaCompletePartialOrder.ωSup (constChain (⊥ : α)) = ⊥ := by
  apply le_antisymm
  · apply OmegaCompletePartialOrder.ωSup_le
    intro i; simp
  · exact bot_le

/-- ωSup is monotone with respect to pointwise ordering of chains. -/
theorem ωSup_le_ωSup {c₁ c₂ : Chain α} (h : ∀ i, c₁ i ≤ c₂ i) :
    OmegaCompletePartialOrder.ωSup c₁ ≤ OmegaCompletePartialOrder.ωSup c₂ := by
  apply OmegaCompletePartialOrder.ωSup_le
  intro i
  exact le_trans (h i) (OmegaCompletePartialOrder.le_ωSup c₂ i)

/-- The chain `i ↦ c i ⊔ x` is ascending. -/
def supChain (c : Chain α) (x : α) : Chain α :=
  ⟨fun i => c i ⊔ x, fun _ _ h => sup_le_sup_right (c.monotone h) x⟩

@[simp]
theorem supChain_coe (c : Chain α) (x : α) (i : ℕ) : (supChain c x) i = c i ⊔ x := rfl

/-- `ωSup c ⊔ x = ωSup (c · ⊔ x)` in any σ-complete lattice. -/
theorem ωSup_sup_eq (c : Chain α) (x : α) :
    OmegaCompletePartialOrder.ωSup c ⊔ x =
    OmegaCompletePartialOrder.ωSup (supChain c x) := by
  apply le_antisymm
  · apply sup_le
    · apply OmegaCompletePartialOrder.ωSup_le; intro i
      exact le_trans le_sup_left (OmegaCompletePartialOrder.le_ωSup (supChain c x) i)
    · exact le_trans le_sup_right (OmegaCompletePartialOrder.le_ωSup (supChain c x) 0)
  · apply OmegaCompletePartialOrder.ωSup_le; intro i
    exact sup_le_sup_right (OmegaCompletePartialOrder.le_ωSup c i) x

end SigmaCompleteLattice

open SigmaCompleteLattice in
/-- A σ-frame is a σ-complete lattice satisfying the σ-distributive law:
finite meets distribute over countable joins (ascending chain suprema).

This is the countable analogue of `Order.Frame`. -/
class SigmaFrame (α : Type u) extends SigmaCompleteLattice α, DistribLattice α where
  /-- The σ-distributive law: `x ⊓ ωSup c ≤ ωSup (i ↦ x ⊓ c i)`. -/
  inf_ωSup_le (x : α) (c : Chain α) :
    x ⊓ ωSup c ≤ ωSup (infChain x c)

namespace SigmaFrame
variable {α : Type u} [SigmaFrame α]

/-- The σ-distributive law as an equality. -/
theorem inf_ωSup_eq (x : α) (c : Chain α) :
    x ⊓ OmegaCompletePartialOrder.ωSup c =
    OmegaCompletePartialOrder.ωSup (SigmaCompleteLattice.infChain x c) := by
  apply le_antisymm
  · exact inf_ωSup_le x c
  · apply OmegaCompletePartialOrder.ωSup_le
    intro i
    simp only [SigmaCompleteLattice.infChain_coe]
    exact inf_le_inf_left x (OmegaCompletePartialOrder.le_ωSup c i)

/-- Symmetric version: `ωSup c ⊓ x = ωSup (c · ⊓ x)`. -/
theorem ωSup_inf_eq (c : Chain α) (x : α) :
    OmegaCompletePartialOrder.ωSup c ⊓ x =
    OmegaCompletePartialOrder.ωSup
      (⟨fun i => c i ⊓ x, fun _ _ h => inf_le_inf_right x (c.monotone h)⟩ : Chain α) := by
  rw [inf_comm]
  conv_rhs => rw [show (⟨fun i => c i ⊓ x, _⟩ : Chain α) =
    SigmaCompleteLattice.infChain x c from by ext i; simp [SigmaCompleteLattice.infChain, inf_comm]]
  exact inf_ωSup_eq x c

/-- ωSup distributes over ⊓ from the left in a σ-frame: `x ⊓ ωSup c ≤ ωSup (x ⊓ c ·)`. -/
theorem inf_ωSup_le' (x : α) (c : Chain α) :
    x ⊓ OmegaCompletePartialOrder.ωSup c ≤
    OmegaCompletePartialOrder.ωSup (SigmaCompleteLattice.infChain x c) :=
  inf_ωSup_le x c

-- Note: finite distributivity (a ⊓ (b ⊔ c) = (a ⊓ b) ⊔ (a ⊓ c)) does NOT follow
-- from σ-distributivity over ascending chains alone, because b ⊔ c cannot be
-- expressed as an ωSup in a way that avoids circularity.
-- Simpson's definition of σ-frame uses countable joins of arbitrary families
-- (not just ascending chains), from which finite distributivity is immediate.
-- Since our σ-frames use ascending-chain ωSup, we add DistribLattice as a
-- requirement. See the class definition above.

end SigmaFrame

/-! ## Future work

- `SigmaCoframe`: dual of `SigmaFrame` where `⊔` distributes over countable meets.
  Simpson uses coframes for the sublocale lattice `S(X)`.
- `SigmaFrame.ωSup_eq_bot_iff`: characterize when `ωSup c = ⊥`
- `SigmaFrame.ωSup_sup`: interaction of `ωSup` with `⊔`
- Partial suprema: given an arbitrary countable family `f : ℕ → α`, construct the ascending
  chain `i ↦ f 0 ⊔ f 1 ⊔ ... ⊔ f i` and show its `ωSup` is the countable join.
  This justifies that ascending-chain sups suffice for all countable joins.
-/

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
    change x ⊓ (⨆ i, c i) ≤ (⨆ i, (SigmaCompleteLattice.infChain x c) i)
    simp only [SigmaCompleteLattice.infChain_coe, inf_iSup_eq, le_refl]
