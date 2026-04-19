/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import Mathlib.Order.BooleanAlgebra.Basic
import Mathlib.Order.Disjoint

/-!
# Arc B — Clopen (complemented) elements of a bounded lattice

A **clopen** element of a bounded lattice `X` is one that has a complement:
some `y` with `x ⊓ y = ⊥` and `x ⊔ y = ⊤`. Equivalently, `IsCompl x y`.

We bundle the chosen complement as data (cf. `BooleanSub` in
`Congruence/Frame.lean`, which is essentially `Clopen (SigmaSublocale α)`).
Bundling keeps the Boolean-algebra operations computable and avoids
`Classical.choose`; uniqueness of complements in a distributive lattice makes
`Clopen.ext` equate any two clopens that share the underlying element.

This file is the generic, σ-frame-agnostic version of the notion used in
Bernardes' pointfree integration (`docs/p2517.pdf`) and in our
`ROADMAP_INTEGRATION.md` Arc B. Specializing `X := SigmaSublocale L`
recovers the clopen σ-sublocales, i.e. the "indicator domains" for
characteristic functions and simple functions.
-/

universe u

namespace LocaleLean
namespace Integration

/-- A clopen (complemented) element of a bounded lattice `X`, bundled together
with a chosen complement and the `IsCompl` witness.

Two `Clopen`s are equal iff their underlying elements `elt` agree, once `X` is
distributive — see `Clopen.ext`. -/
structure Clopen (X : Type u) [Lattice X] [BoundedOrder X] where
  /-- The underlying element. -/
  elt : X
  /-- A chosen complement of `elt`. Unique when `X` is distributive, but carried
  as data so the Boolean-algebra operations on `Clopen X` are computable. -/
  compl : X
  /-- Witness that `elt` and `compl` are complementary. -/
  isCompl' : IsCompl elt compl

namespace Clopen

variable {X : Type u}

section Lattice

variable [DistribLattice X] [BoundedOrder X]

instance : Coe (Clopen X) X := ⟨Clopen.elt⟩

@[simp] theorem coe_mk (x y : X) (h : IsCompl x y) :
    ((⟨x, y, h⟩ : Clopen X) : X) = x := rfl

/-- Two clopens are equal once their underlying elements agree. Uses uniqueness
of complements in a distributive lattice. -/
@[ext] theorem ext {Y Z : Clopen X} (h : Y.elt = Z.elt) : Y = Z := by
  obtain ⟨Yt, Yc, Yi⟩ := Y; obtain ⟨Zt, Zc, Zi⟩ := Z
  cases h
  congr 1
  exact Yi.right_unique Zi

theorem elt_injective : Function.Injective (Clopen.elt : Clopen X → X) :=
  fun _ _ h => ext h

instance : PartialOrder (Clopen X) := PartialOrder.lift Clopen.elt elt_injective

@[simp] theorem coe_le_coe {Y Z : Clopen X} : (Y : X) ≤ Z ↔ Y ≤ Z := Iff.rfl

@[simp] theorem coe_eq_coe {Y Z : Clopen X} : (Y : X) = Z ↔ Y = Z :=
  ⟨fun h => ext h, congrArg _⟩

/-! ### Lattice operations -/

instance : Bot (Clopen X) := ⟨⟨⊥, ⊤, isCompl_bot_top⟩⟩
instance : Top (Clopen X) := ⟨⟨⊤, ⊥, isCompl_top_bot⟩⟩
instance : Min (Clopen X) :=
  ⟨fun Y Z => ⟨Y.elt ⊓ Z.elt, Y.compl ⊔ Z.compl, IsCompl.inf_sup Y.isCompl' Z.isCompl'⟩⟩
instance : Max (Clopen X) :=
  ⟨fun Y Z => ⟨Y.elt ⊔ Z.elt, Y.compl ⊓ Z.compl, IsCompl.sup_inf Y.isCompl' Z.isCompl'⟩⟩
instance : HasCompl (Clopen X) := ⟨fun Y => ⟨Y.compl, Y.elt, Y.isCompl'.symm⟩⟩

@[simp] theorem coe_bot : ((⊥ : Clopen X) : X) = ⊥ := rfl
@[simp] theorem coe_top : ((⊤ : Clopen X) : X) = ⊤ := rfl
@[simp] theorem coe_inf (Y Z : Clopen X) : ((Y ⊓ Z : Clopen X) : X) = Y ⊓ Z := rfl
@[simp] theorem coe_sup (Y Z : Clopen X) : ((Y ⊔ Z : Clopen X) : X) = Y ⊔ Z := rfl
@[simp] theorem coe_compl (Y : Clopen X) : ((Yᶜ : Clopen X) : X) = Y.compl := rfl

@[simp] theorem compl_elt (Y : Clopen X) : (Yᶜ).elt = Y.compl := rfl
@[simp] theorem compl_compl_field (Y : Clopen X) : (Yᶜ).compl = Y.elt := rfl

/-- Reversed form of `coe_compl`: the stored complement field agrees with the
`Yᶜ` complement in the ambient lattice. -/
theorem isCompl_coe_coe_compl (Y : Clopen X) :
    IsCompl (Y : X) ((Yᶜ : Clopen X) : X) := Y.isCompl'

end Lattice

section BooleanAlgebra

variable [DistribLattice X] [BoundedOrder X]

instance : Lattice (Clopen X) where
  sup := (· ⊔ ·)
  le_sup_left Y Z := show (Y : X) ≤ Y ⊔ Z from le_sup_left
  le_sup_right Y Z := show (Z : X) ≤ Y ⊔ Z from le_sup_right
  sup_le Y Z W hY hZ := show (Y ⊔ Z : X) ≤ W from sup_le hY hZ
  inf := (· ⊓ ·)
  inf_le_left Y Z := show (Y ⊓ Z : X) ≤ Y from inf_le_left
  inf_le_right Y Z := show (Y ⊓ Z : X) ≤ Z from inf_le_right
  le_inf Y Z W hY hZ := show (Y : X) ≤ Z ⊓ W from le_inf hY hZ

instance : DistribLattice (Clopen X) where
  le_sup_inf Y Z W := by
    change ((Y ⊔ Z) ⊓ (Y ⊔ W) : X) ≤ Y ⊔ Z ⊓ W
    exact le_sup_inf

instance : BoundedOrder (Clopen X) where
  le_top Y := show (Y : X) ≤ ⊤ from le_top
  bot_le Y := show (⊥ : X) ≤ Y from bot_le

instance : BooleanAlgebra (Clopen X) :=
  { (inferInstance : DistribLattice (Clopen X)),
    (inferInstance : BoundedOrder (Clopen X)),
    (inferInstance : HasCompl (Clopen X)) with
    inf_compl_le_bot := fun Y => by
      change ((Y : X) ⊓ Y.compl) ≤ ⊥
      exact Y.isCompl'.disjoint.le_bot
    top_le_sup_compl := fun Y => by
      change (⊤ : X) ≤ (Y : X) ⊔ Y.compl
      exact Y.isCompl'.codisjoint.top_le
    sdiff := fun Y Z => Y ⊓ Zᶜ
    sdiff_eq := fun _ _ => rfl
    himp := fun Y Z => Z ⊔ Yᶜ
    himp_eq := fun _ _ => rfl }

end BooleanAlgebra

/-! ### Smart constructor from an `IsCompl` witness -/

section OfIsCompl

variable [Lattice X] [BoundedOrder X]

/-- Bundle an element together with a complement witness. Useful for the
embeddings `closedSub`, `openSub`, etc. -/
@[simps]
def ofIsCompl {x y : X} (h : IsCompl x y) : Clopen X := ⟨x, y, h⟩

end OfIsCompl

/-! ### Order-duality bridge

In a bounded lattice, `IsCompl` is self-dual (`Mathlib.Order.Disjoint`
§`isCompl_toDual_iff`): a complemented element of `L` is the same data as
a complemented element of `Lᵒᵈ`, with `elt`/`compl` roles preserved
(**not** swapped — both get `OrderDual.toDual`).

This is the bridge used to apply `χ : Clopen X → (Reals →σ X)` with
`X = (SigmaSublocale L)ᵒᵈ` (i.e. Bernardes' `𝒞(L)`) starting from a
`Clopen (SigmaSublocale L)` obtained via `ofClosedSub`/`ofOpenSub`. -/

section Dual

variable [DistribLattice X] [BoundedOrder X]

/-- Transport a `Clopen L` to a `Clopen Lᵒᵈ` via `OrderDual.toDual` on both
`elt` and `compl`. -/
def toDual (c : Clopen X) : Clopen (Xᵒᵈ) :=
  ⟨OrderDual.toDual c.elt, OrderDual.toDual c.compl, c.isCompl'.dual⟩

/-- Transport a `Clopen Lᵒᵈ` back to a `Clopen L`. -/
def ofDual (c : Clopen (Xᵒᵈ)) : Clopen X :=
  ⟨OrderDual.ofDual c.elt, OrderDual.ofDual c.compl,
    (isCompl_toDual_iff.mp c.isCompl')⟩

@[simp] theorem toDual_elt (c : Clopen X) :
    (toDual c).elt = OrderDual.toDual c.elt := rfl
@[simp] theorem toDual_compl (c : Clopen X) :
    (toDual c).compl = OrderDual.toDual c.compl := rfl

/-- `Clopen L ≃ Clopen Lᵒᵈ`: the two are equivalent as bundles of
complemented-element data. -/
@[simps]
def dualEquiv : Clopen X ≃ Clopen (Xᵒᵈ) where
  toFun := toDual
  invFun := ofDual
  left_inv _ := rfl
  right_inv _ := rfl

end Dual

end Clopen

end Integration
end LocaleLean
