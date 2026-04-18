/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LocaleLean.Reals.MulOps

/-!
# `C X` as an `ℝ`-algebra

The constants embedding `ofReal : ℝ → C X` is already a ring hom by
construction (`ofReal_zero`, `ofReal_one`, `ofReal_add`, `ofReal_mul` were
landed alongside the additive-group / commutative-ring instances on `C X`).
This file packages it as `Reals.C.ofRealHom : ℝ →+* C X` and registers the
resulting `Algebra ℝ (C X)` instance via `RingHom.toAlgebra`.

With this in place, the full Mathlib algebra API becomes available on `C X`:
`algebraMap`, `(c : ℝ) • f`, `Module ℝ (C X)`, `IsScalarTower ℝ (C X) (C X)`, etc.

## Main definitions

* `Reals.C.ofRealHom : ℝ →+* C X` — `ofReal` as a ring homomorphism.
* `instance : Algebra ℝ (C X)` — registered via `RingHom.toAlgebra ofRealHom`.

## Main results

* `Reals.C.algebraMap_eq_ofReal` — `algebraMap ℝ (C X) = ofReal` as ring homs.
* `Reals.C.algebraMap_apply` — `algebraMap ℝ (C X) c = ofReal c`.
* `Reals.C.smul_def` — `c • f = ofReal c * f`.
-/

universe u

namespace Reals

namespace C

variable {X : Type u} [SigmaFrame X]

/-- The ring homomorphism `ℝ →+* C X` packaging the constants embedding. -/
noncomputable def ofRealHom : ℝ →+* C X where
  toFun := ofReal
  map_one' := ofReal_one_eq_one
  map_mul' x y := ofReal_mul x y
  map_zero' := ofReal_zero_eq_zero
  map_add' x y := ofReal_add x y

@[simp] theorem ofRealHom_apply (c : ℝ) : (ofRealHom : ℝ → C X) c = ofReal c := rfl

/-- `Algebra ℝ (C X)` via `RingHom.toAlgebra` on `ofRealHom`. -/
noncomputable instance : Algebra ℝ (C X) := RingHom.toAlgebra (ofRealHom (X := X))

@[simp] theorem algebraMap_eq_ofRealHom :
    algebraMap ℝ (C X) = ofRealHom := rfl

@[simp] theorem algebraMap_apply (c : ℝ) :
    algebraMap ℝ (C X) c = ofReal c := rfl

theorem smul_def (c : ℝ) (f : C X) : c • f = ofReal c * f :=
  Algebra.smul_def c f

/-- `IsScalarTower ℝ (C X) (C X)`: `c • (f * g) = (c • f) * g`. Auto-derived
from `Algebra ℝ (C X)` via `IsScalarTower.right`; recorded here as a check. -/
example : IsScalarTower ℝ (C X) (C X) := inferInstance

/-- `SMulCommClass ℝ (C X) (C X)`: `c • (f * g) = f * (c • g)`. Follows from
`Algebra.commutes` + commutativity of `*` in `C X`. Not auto-derived (Mathlib
only provides the generic `IsScalarTower.right`); we register it manually. -/
noncomputable instance : SMulCommClass ℝ (C X) (C X) where
  smul_comm c f g := by
    rw [smul_eq_mul, smul_eq_mul, smul_def, smul_def, mul_left_comm]

end C

end Reals
