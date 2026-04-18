/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import Mathlib.Order.OmegaCompletePartialOrder
import Mathlib.Order.CompleteBooleanAlgebra
import Mathlib.Logic.Encodable.Basic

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

/-- Notation for σSup: `⋁σ f` is `σSup f`. -/
scoped notation "⋁σ " => σSup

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

/-- Two families with the same set of upper bounds have equal σSup. -/
theorem σSup_eq_σSup_of_forall_exists_le {f g : ℕ → α}
    (hfg : ∀ i, ∃ j, f i ≤ g j) (hgf : ∀ i, ∃ j, g i ≤ f j) :
    σSup f = σSup g := by
  apply le_antisymm
  · apply σSup_le; intro i
    obtain ⟨j, hj⟩ := hfg i
    exact le_trans hj (le_σSup g j)
  · apply σSup_le; intro i
    obtain ⟨j, hj⟩ := hgf i
    exact le_trans hj (le_σSup f j)

/-- σSup distributes over `⊔` from the right: `σSup f ⊔ x = σSup (f · ⊔ x)`. -/
theorem σSup_sup_eq (f : ℕ → α) (x : α) :
    σSup f ⊔ x = σSup (fun i => f i ⊔ x) := by
  apply le_antisymm
  · apply sup_le
    · exact σSup_le_σSup (fun i => le_sup_left)
    · exact le_trans le_sup_right (le_σSup (fun i => f i ⊔ x) 0)
  · apply σSup_le; intro i
    exact sup_le_sup_right (le_σSup f i) x

/-- Symmetric version: `x ⊔ σSup f = σSup (x ⊔ f ·)`. -/
theorem sup_σSup_eq (x : α) (f : ℕ → α) :
    x ⊔ σSup f = σSup (fun i => x ⊔ f i) := by
  rw [sup_comm, σSup_sup_eq]; congr 1; ext; rw [sup_comm]

/-- `⊥ ≤ σSup f` for any family. -/
theorem bot_le_σSup (f : ℕ → α) : ⊥ ≤ σSup f :=
  le_trans bot_le (le_σSup f 0)

/-- σSup of a family bounded above by `x`. -/
theorem σSup_le_iff {f : ℕ → α} {x : α} : σSup f ≤ x ↔ ∀ i, f i ≤ x :=
  ⟨fun h i => le_trans (le_σSup f i) h, σSup_le f x⟩

/-- An `OmegaCompletePartialOrder` instance derived from `SigmaCompleteLattice`.

Note: this defines `ωSup c = σSup c`. Mathlib's chain-based lemmas will unfold to
our `σSup` through this instance, which should generally simplify fine. If a proof
gets stuck on `ωSup`/`σSup` mismatch, `SigmaCompleteLattice.ωSup_eq_σSup` can help. -/
instance toOmegaCompletePartialOrder : OmegaCompletePartialOrder α where
  ωSup c := σSup c
  le_ωSup c i := le_σSup c i
  ωSup_le c _ h := σSup_le c _ h

theorem ωSup_eq_σSup (c : Chain α) :
    OmegaCompletePartialOrder.ωSup c = σSup c := rfl

/-! ### Countable joins indexed by Encodable types -/

/-- σSup indexed by an `Encodable` type. For elements not in the range of the encoding,
we use `⊥` as a default. -/
noncomputable def σiSup {ι : Type*} [Encodable ι] (f : ι → α) : α :=
  σSup (fun n => match Encodable.decode (α := ι) n with | some i => f i | none => ⊥)

theorem le_σiSup {ι : Type*} [Encodable ι] (f : ι → α) (i : ι) :
    f i ≤ σiSup f := by
  unfold σiSup
  apply le_trans _ (le_σSup _ (Encodable.encode i))
  simp [Encodable.encodek]

theorem σiSup_le {ι : Type*} [Encodable ι] (f : ι → α) (x : α)
    (h : ∀ i, f i ≤ x) : σiSup f ≤ x := by
  unfold σiSup
  apply σSup_le; intro n
  match Encodable.decode (α := ι) n with
  | some i => exact h i
  | none => exact bot_le

/-- "Conditional σiSup is bounded": if each term with `P i` holding is `≤ y`,
the whole σiSup is `≤ y`. Folds the common `apply σiSup_le; intro i; by_cases hP;
swap; · rw [if_neg hP]; exact bot_le; rw [if_pos hP]` boilerplate. -/
theorem σiSup_cond_le {ι : Type*} [Encodable ι] {P : ι → Prop} [DecidablePred P]
    (f : ι → α) (y : α) (h : ∀ i, P i → f i ≤ y) :
    σiSup (fun i => if P i then f i else ⊥) ≤ y := by
  apply σiSup_le
  intro i
  by_cases hP : P i
  · rw [if_pos hP]; exact h i hP
  · rw [if_neg hP]; exact bot_le

/-- "Element embeds into conditional σiSup": if `P i` holds, then `f i` is below
the `σiSup` of the conditioned function. Folds the common `calc f i = (if P i
then f i else ⊥) := (if_pos hP).symm; _ ≤ _ := le_σiSup _ i` chain. -/
theorem le_σiSup_of_cond {ι : Type*} [Encodable ι] {P : ι → Prop} [DecidablePred P]
    (f : ι → α) (i : ι) (hP : P i) :
    f i ≤ σiSup (fun j => if P j then f j else ⊥) := by
  have hle := le_σiSup (fun j => if P j then f j else ⊥) i
  rwa [if_pos hP] at hle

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

/-- `⊓` distributes over `⊔` in any σ-frame. This is the key lemma from which
`DistribLattice` is derived. The proof expresses `y ⊔ z` as a two-element `σSup`
and applies the σ-distributive law. -/
theorem inf_sup_left (x y z : α) : x ⊓ (y ⊔ z) = (x ⊓ y) ⊔ (x ⊓ z) := by
  apply le_antisymm
  · rw [SigmaCompleteLattice.sup_eq_σSup y z, inf_σSup_eq]
    apply SigmaCompleteLattice.σSup_le; intro i
    match i with
    | 0 => exact le_sup_left
    | _ + 1 => exact le_sup_right
  · apply sup_le
    · exact inf_le_inf_left x le_sup_left
    · exact inf_le_inf_left x le_sup_right

/-- Every σ-frame is a distributive lattice. -/
instance toDistribLattice : DistribLattice α where
  le_sup_inf a b c := by
    have hab_a : (a ⊔ b) ⊓ a = a := inf_eq_right.mpr le_sup_left
    calc (a ⊔ b) ⊓ (a ⊔ c)
        = ((a ⊔ b) ⊓ a) ⊔ ((a ⊔ b) ⊓ c) := inf_sup_left (a ⊔ b) a c
      _ = a ⊔ ((a ⊔ b) ⊓ c) := by rw [hab_a]
      _ = a ⊔ (c ⊓ (a ⊔ b)) := by rw [inf_comm]
      _ = a ⊔ ((c ⊓ a) ⊔ (c ⊓ b)) := by rw [inf_sup_left]
      _ ≤ a ⊔ (a ⊔ (b ⊓ c)) := by
          apply sup_le_sup_left; apply sup_le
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

/-! ### σiSup distributivity -/

namespace SigmaCompleteLattice

variable {α : Type u} [SigmaFrame α]

/-- σ-distributive law for `σiSup` (right form). -/
theorem σiSup_inf_eq {ι : Type*} [Encodable ι] (f : ι → α) (x : α) :
    σiSup f ⊓ x = σiSup (fun i => f i ⊓ x) := by
  unfold σiSup
  rw [SigmaFrame.σSup_inf_eq]
  congr 1; ext n
  rcases Encodable.decode (α := ι) n with _ | i
  · simp
  · simp

/-- σ-distributive law for `σiSup` (left form). -/
theorem inf_σiSup_eq {ι : Type*} [Encodable ι] (x : α) (f : ι → α) :
    x ⊓ σiSup f = σiSup (fun i => x ⊓ f i) := by
  rw [inf_comm, σiSup_inf_eq]
  congr 1; ext i; rw [inf_comm]

end SigmaCompleteLattice

/-! ## Median (majority) term

The *median* operation `median(x, a, y) = (x ⊓ a) ⊔ (a ⊓ y) ⊔ (x ⊓ y)` is a majority
term for distributive lattices: `m(x,x,y) = x`, `m(x,y,x) = x`, `m(x,y,y) = y`.

It preserves `⊓` and `σSup` in the middle argument, which makes it the standard tool
from universal algebra for proving congruence distributivity (Jónsson's theorem). -/

namespace SigmaFrame

variable {α : Type u} [SigmaFrame α]

/-- The median (majority) operation on a distributive lattice. -/
def median (x a y : α) : α := (x ⊓ a) ⊔ (a ⊓ y) ⊔ (x ⊓ y)

theorem median_self_left (x y : α) : median x x y = x := by
  unfold median; rw [inf_idem, sup_inf_self, sup_inf_self]

theorem median_self_right (x y : α) : median x y y = y := by
  simp [median]

theorem median_self_outer (x a : α) : median x a x = x := by
  unfold median
  rw [inf_comm a x, sup_idem, inf_idem, sup_comm, sup_inf_self]

/-- The median preserves `⊓` in the middle argument.

Proof: factor out the common `(x ⊓ y)` using `sup_inf_right`, collapse the
inner inf using `inf_sup_left` and `inf_inf_inf_comm`, then re-expand. -/
theorem median_inf_mid (x a₁ a₂ y : α) :
    median x (a₁ ⊓ a₂) y = median x a₁ y ⊓ median x a₂ y := by
  unfold median; symm
  calc ((x ⊓ a₁) ⊔ (a₁ ⊓ y) ⊔ (x ⊓ y)) ⊓ ((x ⊓ a₂) ⊔ (a₂ ⊓ y) ⊔ (x ⊓ y))
      = ((x ⊓ a₁) ⊔ (a₁ ⊓ y)) ⊓ ((x ⊓ a₂) ⊔ (a₂ ⊓ y)) ⊔ (x ⊓ y) := by
        rw [← sup_inf_right]
    _ = (a₁ ⊓ (x ⊔ y)) ⊓ (a₂ ⊓ (x ⊔ y)) ⊔ (x ⊓ y) := by
        rw [inf_comm x a₁, ← inf_sup_left, inf_comm x a₂, ← inf_sup_left]
    _ = (a₁ ⊓ a₂) ⊓ (x ⊔ y) ⊔ (x ⊓ y) := by
        rw [inf_inf_inf_comm, inf_idem]
    _ = (x ⊓ (a₁ ⊓ a₂)) ⊔ ((a₁ ⊓ a₂) ⊓ y) ⊔ (x ⊓ y) := by
        rw [inf_sup_left, inf_comm (a₁ ⊓ a₂) x]

/-- The median preserves `σSup` in the middle argument. -/
theorem median_σSup_mid (x y : α) (f : ℕ → α) :
    median x (SigmaCompleteLattice.σSup f) y =
    SigmaCompleteLattice.σSup (fun i => median x (f i) y) := by
  unfold median
  rw [inf_σSup_eq, σSup_inf_eq]
  set A := fun i => x ⊓ f i
  set B := fun i => f i ⊓ y
  set C := x ⊓ y
  set M := fun i => A i ⊔ B i ⊔ C
  apply le_antisymm
  · apply sup_le (sup_le _ _) _
    · exact SigmaCompleteLattice.σSup_le_σSup
        (fun i => (le_sup_left (b := B i)).trans (le_sup_left (b := C)))
    · exact SigmaCompleteLattice.σSup_le_σSup
        (fun i => (le_sup_right (a := A i)).trans (le_sup_left (b := C)))
    · exact le_trans (le_sup_right (a := A 0 ⊔ B 0))
        (SigmaCompleteLattice.le_σSup M 0)
  · apply SigmaCompleteLattice.σSup_le; intro i
    exact sup_le (sup_le
      ((SigmaCompleteLattice.le_σSup A i).trans (le_sup_left.trans le_sup_left))
      ((SigmaCompleteLattice.le_σSup B i).trans (le_sup_right.trans le_sup_left)))
      le_sup_right

end SigmaFrame

/-! ## Future work

- `SigmaCoframe`: dual of `SigmaFrame` where `⊔` distributes over countable meets.
- Partial suprema: `σSup f = ωSup (fun n => f 0 ⊔ ... ⊔ f n)` — the equivalence
  between arbitrary countable joins and ascending chain joins.
- `σiSup` distributivity: `x ⊓ σiSup f = σiSup (x ⊓ f ·)` for σ-frames.
-/
