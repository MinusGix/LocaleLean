/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LocaleLean.SigmaFrame
import LocaleLean.SigmaFrameHom

/-!
# Sigma-sublocales

A *σ-sublocale* `Y` of a σ-locale `X` is presented as a congruence relation `=_Y` on
the σ-frame `O(X)`, compatible with finite meets (`⊓`), binary joins (`⊔`), and
ascending chain suprema (`ωSup`).

The intuition is that `U =_Y V` means the opens `U` and `V` "coincide on the part Y".
The quotient `O(X) / =_Y` is the σ-frame of opens of `Y`.

## Main definitions

* `SigmaCongr` — a congruence on a σ-frame (presents a σ-sublocale)
* `SigmaCongr.openSub` — open σ-sublocale associated to an open
* `SigmaCongr.closedSub` — closed σ-sublocale associated to an open

## Design notes

Simpson (Definition 3.6) requires compatibility with `⊓` and arbitrary countable `⋃`.
Since our σ-frames use `ωSup` of ascending chains (not arbitrary countable families),
we explicitly require compatibility with `⊔` as well, since binary join is not a special
case of ascending chain supremum.

## References

* [A. Simpson, *Measure, Randomness, and Sublocales*][simpson2011], Definition 3.6
-/

open OmegaCompletePartialOrder (Chain)

universe u

/-- A σ-congruence on a σ-frame is an equivalence relation compatible with `⊓`, `⊔`,
and `ωSup`. This presents a σ-sublocale (Simpson, Definition 3.6). -/
structure SigmaCongr (α : Type u) [SigmaFrame α] where
  /-- The underlying relation. -/
  rel : α → α → Prop
  /-- The relation is an equivalence relation. -/
  equiv : Equivalence rel
  /-- Compatible with finite meets. -/
  inf_congr {a a' b b'} : rel a a' → rel b b' → rel (a ⊓ b) (a' ⊓ b')
  /-- Compatible with binary joins. -/
  sup_congr {a a' b b'} : rel a a' → rel b b' → rel (a ⊔ b) (a' ⊔ b')
  /-- Compatible with ωSup of ascending chains. -/
  ωSup_congr {c d : Chain α} : (∀ i, rel (c i) (d i)) →
    rel (OmegaCompletePartialOrder.ωSup c) (OmegaCompletePartialOrder.ωSup d)

namespace SigmaCongr

variable {α : Type u} [SigmaFrame α]

theorem refl (Y : SigmaCongr α) (a : α) : Y.rel a a := Y.equiv.refl a
theorem symm (Y : SigmaCongr α) {a b : α} : Y.rel a b → Y.rel b a := Y.equiv.symm
theorem trans (Y : SigmaCongr α) {a b c : α} : Y.rel a b → Y.rel b c → Y.rel a c :=
  Y.equiv.trans

/-- The congruence as a `Setoid`. -/
def toSetoid (Y : SigmaCongr α) : Setoid α where
  r := Y.rel
  iseqv := Y.equiv

/-! ### Ordering -/

instance : LE (SigmaCongr α) where
  le Y Z := ∀ a b, Z.rel a b → Y.rel a b

instance : Preorder (SigmaCongr α) where
  le_refl _ _ _ h := h
  le_trans _ _ _ hYZ hZW a b hW := hYZ a b (hZW a b hW)

/-! ### Distinguished σ-sublocales -/

/-- The total σ-sublocale `X`. Its congruence is equality. Top element of `S(X)`. -/
def total : SigmaCongr α where
  rel := Eq
  equiv := eq_equivalence
  inf_congr h₁ h₂ := congrArg₂ (· ⊓ ·) h₁ h₂
  sup_congr h₁ h₂ := congrArg₂ (· ⊔ ·) h₁ h₂
  ωSup_congr {c d} h := by
    have : c = d := by ext i; exact h i
    rw [this]

/-- The empty σ-sublocale. Its congruence identifies everything. Bottom of `S(X)`. -/
def empty : SigmaCongr α where
  rel _ _ := True
  equiv := ⟨fun _ => trivial, fun _ => trivial, fun _ _ => trivial⟩
  inf_congr _ _ := trivial
  sup_congr _ _ := trivial
  ωSup_congr _ := trivial

instance : Top (SigmaCongr α) where top := total
instance : Bot (SigmaCongr α) where bot := empty

theorem le_top (Y : SigmaCongr α) : Y ≤ ⊤ := fun _ _ h => h ▸ Y.refl _
theorem bot_le (Y : SigmaCongr α) : ⊥ ≤ Y := fun _ _ _ => trivial

/-! ### Open and closed σ-sublocales (Simpson, Definition 3.8) -/

/-- The *open σ-sublocale* associated to `W`. `U =_W V ⟺ U ⊓ W = V ⊓ W`. -/
def openSub (W : α) : SigmaCongr α where
  rel U V := U ⊓ W = V ⊓ W
  equiv := ⟨fun _ => rfl, Eq.symm, Eq.trans⟩
  inf_congr {a a' b b'} (ha : a ⊓ W = a' ⊓ W) (hb : b ⊓ W = b' ⊓ W) := by
    show (a ⊓ b) ⊓ W = (a' ⊓ b') ⊓ W
    have lhs : (a ⊓ b) ⊓ W = (a ⊓ W) ⊓ (b ⊓ W) := by rw [inf_inf_inf_comm, inf_idem]
    have rhs : (a' ⊓ b') ⊓ W = (a' ⊓ W) ⊓ (b' ⊓ W) := by rw [inf_inf_inf_comm, inf_idem]
    rw [lhs, ha, hb, ← rhs]
  sup_congr {a a' b b'} (ha : a ⊓ W = a' ⊓ W) (hb : b ⊓ W = b' ⊓ W) := by
    show (a ⊔ b) ⊓ W = (a' ⊔ b') ⊓ W
    rw [inf_sup_right a b W, ha, hb, ← inf_sup_right a' b' W]
  ωSup_congr {c d} (h : ∀ i, c i ⊓ W = d i ⊓ W) := by
    show OmegaCompletePartialOrder.ωSup c ⊓ W =
         OmegaCompletePartialOrder.ωSup d ⊓ W
    rw [inf_comm, SigmaFrame.inf_ωSup_eq W c,
        inf_comm, SigmaFrame.inf_ωSup_eq W d]
    congr 1; ext i
    simp only [SigmaCompleteLattice.infChain_coe, inf_comm W]
    exact h i

/-- The *closed σ-sublocale* associated to `W`. `U =_{Wᶜ} V ⟺ U ⊔ W = V ⊔ W`. -/
def closedSub (W : α) : SigmaCongr α where
  rel U V := U ⊔ W = V ⊔ W
  equiv := ⟨fun _ => rfl, Eq.symm, Eq.trans⟩
  inf_congr {a a' b b'} (ha : a ⊔ W = a' ⊔ W) (hb : b ⊔ W = b' ⊔ W) := by
    show (a ⊓ b) ⊔ W = (a' ⊓ b') ⊔ W
    rw [sup_inf_right a b W, ha, hb, ← sup_inf_right a' b' W]
  sup_congr {a a' b b'} (ha : a ⊔ W = a' ⊔ W) (hb : b ⊔ W = b' ⊔ W) := by
    show (a ⊔ b) ⊔ W = (a' ⊔ b') ⊔ W
    have lhs : (a ⊔ b) ⊔ W = (a ⊔ W) ⊔ (b ⊔ W) := by rw [sup_sup_sup_comm, sup_idem]
    have rhs : (a' ⊔ b') ⊔ W = (a' ⊔ W) ⊔ (b' ⊔ W) := by rw [sup_sup_sup_comm, sup_idem]
    rw [lhs, ha, hb, ← rhs]
  ωSup_congr {c d} (h : ∀ i, c i ⊔ W = d i ⊔ W) := by
    show OmegaCompletePartialOrder.ωSup c ⊔ W =
         OmegaCompletePartialOrder.ωSup d ⊔ W
    rw [SigmaCompleteLattice.ωSup_sup_eq c W,
        SigmaCompleteLattice.ωSup_sup_eq d W]
    congr 1; ext i
    simp only [SigmaCompleteLattice.supChain_coe]
    exact h i

/-! ## Future work

- Prove `closedSub.ωSup_congr` — needs a lemma `ωSup_sup_eq` showing
  `ωSup c ⊔ x = ωSup (c · ⊔ x)` for ascending chains. This should hold
  in any sigma-complete lattice (not just sigma-frames).
- S(X) is a coframe (Prop 3.7): join = intersection of congruences,
  meet = generated congruence.
- Complementarity: `openSub W` and `closedSub W` are complements in S(X) (Prop 3.9).
- Antisymmetry for the partial order (may need propext or quotient approach).
- Embedding theorems (Prop 3.9.2, 3.9.3).
- Distributivity of open sublocales over meets in S(X) (Prop 3.10).
-/

end SigmaCongr
