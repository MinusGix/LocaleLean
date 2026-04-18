/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LocaleLean.Reals.MinMaxOps

/-!
# `Lattice (AnC X)` — the analytic-order lattice on continuous real-valued functions

`C X = Reals →σ X` carries an inherited σ-frame-hom `LE` from `SigmaFrameHom`,
which is **not** the right order for the meet/join structure of `C.min`/`C.max`
(see `MinMaxOps.lean` header for the counterexample). The right order is the
bi-directional analytic preorder `AnLE'` (defined in `MinMaxOps.lean`), which
*is* a partial order via `hom_ext_of_agree_on_rays`.

Since the σ-frame-hom `LE` on `C X` is inherited via the `abbrev` and Lean
forbids two `LE` instances on definitionally equal types, we define a thin
synonym `AnC X := C X` (a `def`, hence TC-distinct) and register the analytic
`PartialOrder` and `Lattice` there. Coercions between `C X` and `AnC X` are
the identity function (`AnC.mk` / `AnC.toC`).

## Main definitions

* `Reals.AnC X` — the analytic-order view of `C X`.
* `Reals.AnC.mk` / `Reals.AnC.toC` — the identity coercions.
* `instance : Lattice (Reals.AnC X)` — using `C.min`/`C.max` and `AnLE'`.

## Usage

For `f g : C X`, write `(AnC.mk f) ⊓ (AnC.mk g)` to get the analytic meet, or
just work with `f g : AnC X` directly. `(AnC.mk f).toC = f` and vice versa.

For most pointfree-analysis purposes, `AnC.mk f ⊓ AnC.mk g = AnC.mk (C.min f g)`,
so the wrapper is a thin notational layer over `C.min`.
-/

universe u

open SigmaFrame
open scoped SigmaFrame

namespace Reals

/-- The analytic-order view of `C X = Reals →σ X`. Definitionally equal to
`C X`, but TC-distinct: instances on `AnC X` (notably `LE`, `Lattice`) do not
collide with the inherited σ-frame-hom `LE` on `C X`. -/
def AnC (X : Type u) [SigmaFrame X] : Type u := C X

namespace AnC

variable {X : Type u} [SigmaFrame X]

/-- The identity coercion `C X → AnC X`. -/
def mk (f : C X) : AnC X := f

/-- The identity coercion `AnC X → C X`. -/
def toC (f : AnC X) : C X := f

@[simp] theorem mk_toC (f : AnC X) : mk f.toC = f := rfl
@[simp] theorem toC_mk (f : C X) : (mk f).toC = f := rfl

/-! ### The analytic partial order -/

/-- The bi-directional analytic order, registered as `LE` on `AnC X`. -/
instance : LE (AnC X) := ⟨fun f g => C.AnLE' f.toC g.toC⟩

theorem le_def {f g : AnC X} : f ≤ g ↔ C.AnLE' f.toC g.toC := Iff.rfl

instance : PartialOrder (AnC X) where
  le := (· ≤ ·)
  le_refl f := C.AnLE'.rfl f.toC
  le_trans _ _ _ := C.AnLE'.trans
  le_antisymm f g hfg hgf := C.AnLE'.antisymm hfg hgf

/-! ### Inf, Sup, and the `Lattice` instance -/

noncomputable instance : Min (AnC X) := ⟨fun f g => mk (C.min f.toC g.toC)⟩
noncomputable instance : Max (AnC X) := ⟨fun f g => mk (C.max f.toC g.toC)⟩

@[simp] theorem min_def (f g : AnC X) : f ⊓ g = mk (C.min f.toC g.toC) := rfl
@[simp] theorem max_def (f g : AnC X) : f ⊔ g = mk (C.max f.toC g.toC) := rfl

@[simp] theorem mk_min (f g : C X) : mk (C.min f g) = mk f ⊓ mk g := rfl
@[simp] theorem mk_max (f g : C X) : mk (C.max f g) = mk f ⊔ mk g := rfl

noncomputable instance : Lattice (AnC X) where
  inf := (· ⊓ ·)
  sup := (· ⊔ ·)
  le := (· ≤ ·)
  le_refl f := C.AnLE'.rfl f.toC
  le_trans _ _ _ := C.AnLE'.trans
  le_antisymm f g hfg hgf := C.AnLE'.antisymm hfg hgf
  inf_le_left _ _ := C.min_AnLE'_left _ _
  inf_le_right _ _ := C.min_AnLE'_right _ _
  le_inf _ _ _ hac hbc := C.AnLE'.le_min hac hbc
  le_sup_left _ _ := C.max_AnLE'_left _ _
  le_sup_right _ _ := C.max_AnLE'_right _ _
  sup_le _ _ _ hac hbc := C.AnLE'.max_le hac hbc

end AnC

end Reals
