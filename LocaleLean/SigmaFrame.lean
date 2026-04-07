/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import Mathlib.Order.OmegaCompletePartialOrder
import Mathlib.Order.CompleteBooleanAlgebra

/-!
# Sigma-frames

A *σ-frame* is a bounded lattice with countable joins satisfying the σ-distributive law:

  `x ⊓ σSup f = σSup (fun i => x ⊓ f i)`

for any countable family `f : ℕ → α`.

Following Simpson (MRS, Section 2), a lattice is *σ-complete* if it has countable joins.
We take `σSup : (ℕ → α) → α` (join of an arbitrary ℕ-indexed family) as primitive.
This is equivalent to requiring joins of ascending chains, since any countable family
can be made ascending via partial suprema — but using arbitrary families as the primitive
avoids the need to separately axiomatize finite distributivity.

## Main definitions

* `SigmaCompleteLattice` — a bounded lattice with countable joins (`σSup`)
* `SigmaFrame` — a σ-complete lattice with the σ-distributive law

## References

* [A. Simpson, *Measure, Randomness, and Sublocales*][simpson2011]
* [J. Picado and A. Pultr, *Frames and Locales*][picadopultr2012]
-/

universe u

open OmegaCompletePartialOrder (Chain)

/-- A σ-complete lattice is a lattice with top, bottom, and countable joins.

`σSup f` is the least upper bound of the countable family `f : ℕ → α`. -/
class SigmaCompleteLattice (α : Type u) extends Lattice α, BoundedOrder α where
  /-- The countable join. -/
  σSup : (ℕ → α) → α
  /-- Each element of the family is ≤ σSup. -/
  le_σSup (f : ℕ → α) (i : ℕ) : f i ≤ σSup f
  /-- σSup is the least upper bound. -/
  σSup_le (f : ℕ → α) (x : α) : (∀ i, f i ≤ x) → σSup f ≤ x

namespace SigmaCompleteLattice

variable {α : Type u} [SigmaCompleteLattice α]

/-- σSup is monotone with respect to pointwise ordering. -/
theorem σSup_le_σSup {f g : ℕ → α} (h : ∀ i, f i ≤ g i) : σSup f ≤ σSup g :=
  σSup_le f _ (fun i => le_trans (h i) (le_σSup g i))

/-- σSup of a constant family. -/
@[simp]
theorem σSup_const (x : α) : σSup (fun _ : ℕ => x) = x :=
  le_antisymm (σSup_le _ x (fun _ => le_refl _)) (le_σSup (fun _ => x) 0)

/-- Binary join as a σSup. -/
theorem sup_eq_σSup (a b : α) :
    a ⊔ b = σSup (fun i : ℕ => match i with | 0 => a | _ + 1 => b) := by
  apply le_antisymm
  · let f : ℕ → α := fun i => match i with | 0 => a | _ + 1 => b
    exact sup_le (le_σSup f 0) (le_σSup f 1)
  · apply σSup_le; intro i
    match i with
    | 0 => exact le_sup_left
    | _ + 1 => exact le_sup_right

/-- An `OmegaCompletePartialOrder` instance derived from `SigmaCompleteLattice`. -/
instance toOmegaCompletePartialOrder : OmegaCompletePartialOrder α where
  ωSup c := σSup c
  le_ωSup c i := le_σSup c i
  ωSup_le c _ h := σSup_le c _ h

theorem ωSup_eq_σSup (c : Chain α) :
    OmegaCompletePartialOrder.ωSup c = σSup c := rfl

/-- σSup distributes over `⊔` from the right: `σSup f ⊔ x = σSup (f · ⊔ x)`. -/
theorem σSup_sup_eq (f : ℕ → α) (x : α) :
    σSup f ⊔ x = σSup (fun i => f i ⊔ x) := by
  apply le_antisymm
  · apply sup_le
    · exact σSup_le_σSup (fun i => le_sup_left)
    · exact le_trans le_sup_right (le_σSup (fun i => f i ⊔ x) 0)
  · apply σSup_le; intro i
    exact sup_le_sup_right (le_σSup f i) x

end SigmaCompleteLattice

/-- A σ-frame is a σ-complete lattice satisfying the σ-distributive law:
`⊓` distributes over countable joins.

This is the countable analogue of `Order.Frame`. -/
class SigmaFrame (α : Type u) extends SigmaCompleteLattice α where
  /-- The σ-distributive law: `x ⊓ σSup f ≤ σSup (x ⊓ f ·)`. -/
  inf_σSup_le (x : α) (f : ℕ → α) :
    x ⊓ σSup f ≤ σSup (fun i => x ⊓ f i)

namespace SigmaFrame

variable {α : Type u} [SigmaFrame α]

open SigmaCompleteLattice in
/-- The σ-distributive law as an equality. -/
theorem inf_σSup_eq (x : α) (f : ℕ → α) :
    x ⊓ SigmaCompleteLattice.σSup f =
    SigmaCompleteLattice.σSup (fun i => x ⊓ f i) := by
  apply le_antisymm
  · exact inf_σSup_le x f
  · apply σSup_le; intro i
    exact inf_le_inf_left x (le_σSup f i)

/-- Symmetric version. -/
theorem σSup_inf_eq (f : ℕ → α) (x : α) :
    SigmaCompleteLattice.σSup f ⊓ x =
    SigmaCompleteLattice.σSup (fun i => f i ⊓ x) := by
  simp only [inf_comm]; exact inf_σSup_eq x f

/-- Every σ-frame is a distributive lattice.

Finite distributivity follows from the σ-distributive law by expressing `b ⊔ c` as
`σSup (b, c, c, ...)`. -/
instance toDistribLattice : DistribLattice α where
  le_sup_inf a b c := by
    -- We show a ⊓ (b ⊔ c) ≤ (a ⊓ b) ⊔ (a ⊓ c), which implies le_sup_inf.
    -- From σ-distributivity: x ⊓ (y ⊔ z) ≤ (x ⊓ y) ⊔ (x ⊓ z)
    -- From σ-distributivity: x ⊓ (y ⊔ z) ≤ (x ⊓ y) ⊔ (x ⊓ z)
    have isl : ∀ x y z : α, x ⊓ (y ⊔ z) ≤ (x ⊓ y) ⊔ (x ⊓ z) := by
      intro x y z
      rw [SigmaCompleteLattice.sup_eq_σSup y z, inf_σSup_eq]
      apply SigmaCompleteLattice.σSup_le; intro i
      match i with
      | 0 => exact le_sup_left
      | _ + 1 => exact le_sup_right
    -- Derive le_sup_inf: (a ⊔ b) ⊓ (a ⊔ c) ≤ a ⊔ b ⊓ c
    -- (a ⊔ b) ⊓ a = a (absorption), so (a ⊔ b) ⊓ a ⊔ ... simplifies
    have hab_a : (a ⊔ b) ⊓ a = a := inf_eq_right.mpr le_sup_left
    calc (a ⊔ b) ⊓ (a ⊔ c)
        ≤ ((a ⊔ b) ⊓ a) ⊔ ((a ⊔ b) ⊓ c) := isl (a ⊔ b) a c
      _ = a ⊔ ((a ⊔ b) ⊓ c) := by rw [hab_a]
      _ = a ⊔ (c ⊓ (a ⊔ b)) := by rw [inf_comm]
      _ ≤ a ⊔ ((c ⊓ a) ⊔ (c ⊓ b)) := sup_le_sup_left (isl c a b) a
      _ ≤ a ⊔ (a ⊔ (b ⊓ c)) := by
          apply sup_le_sup_left
          apply sup_le
          · exact le_trans inf_le_right le_sup_left
          · exact le_trans (inf_comm c b ▸ le_refl _) le_sup_right
      _ = a ⊔ (b ⊓ c) := by rw [← sup_assoc, sup_idem]

end SigmaFrame

/-- Every `CompleteLattice` gives rise to a `SigmaCompleteLattice`. -/
instance (priority := 100) CompleteLattice.toSigmaCompleteLattice
    {α : Type u} [CompleteLattice α] : SigmaCompleteLattice α where
  σSup f := ⨆ i, f i
  le_σSup f i := le_iSup f i
  σSup_le _ _ h := iSup_le h

/-- Every `Order.Frame` is a `SigmaFrame`. -/
instance (priority := 100) Order.Frame.toSigmaFrame {α : Type u} [Order.Frame α] :
    SigmaFrame α where
  inf_σSup_le x f := by
    change x ⊓ (⨆ i, f i) ≤ ⨆ i, x ⊓ f i
    rw [inf_iSup_eq]

/-! ## Future work

- `SigmaCoframe`: dual of `SigmaFrame` where `⊔` distributes over countable meets.
- Partial suprema: `σSup f = ωSup (fun n => f 0 ⊔ ... ⊔ f n)` — the equivalence
  between arbitrary countable joins and ascending chain joins.
-/
