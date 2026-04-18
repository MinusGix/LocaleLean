/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LocaleLean.Reals.Inv
import LocaleLean.Reals.MulOps

/-!
# Pointfree multiplicative inverse on `C X`

For nowhere-zero `f : C X`, the pointfree inverse `C.inv f h : C X`
represents the classical `1/f`. Defined as `Reals.lift (fun pq => f (invFun pq))`,
which is a σ-frame hom precisely because the nowhere-zero hypothesis
`h : f Reals.nonzero = ⊤` rescues R4 (the only Banaschewski–Mulvey relation
that `invFun` itself violates).

## Main definitions

* `Reals.C.inv (f : C X) (h : NowhereZero f) : C X` — the pointfree `1/f`.

## Main results

* `Reals.C.inv_gen` — `(C.inv f h)(gen p q) = f (invFun (p, q))`.

## Future work (no-ghost question)

`C.mul f (C.inv f h) = ofReal 1` is the "no-ghost" identity for inverses,
parallel to `f + (-f) = 0` (additive) and `f * 0 = 0` (multiplicative-zero).
Geometric content: for `1 ∈ (p, q)`, the σiSup over `MulCond (p, q)` rectangles
covers ⊤ via tight `(a, b)` intervals around each value of `f`. -/

universe u

open SigmaFrame
open scoped SigmaFrame

namespace Reals

namespace C

variable {X : Type u} [SigmaFrame X]

/-! ### Lift respects relations of `Reals` -/

/-- The composed function `(fun pq => f (invFun pq))` lifted via `FreeσFrame.lift`
equals `f.comp (FreeσFrame.lift invFun)`. Both σ-homs agree on `unit pq`. -/
private lemma lift_invComp_eq_comp (f : Reals →σ X) :
    (FreeσFrame.lift (fun pq => f (invFun pq)) : FreeσFrame RealGen →σ X) =
      f.comp (FreeσFrame.lift invFun) := by
  symm
  apply FreeσFrame.lift_unique
  intro pq
  rw [SigmaFrameHom.comp_apply, FreeσFrame.lift_unit]

/-- `(fun pq => f (invFun pq))` respects R1 (meet). -/
private theorem invFun_comp_R1 (f : Reals →σ X) (p q r s : ℚ) :
    FreeσFrame.lift (fun pq => f (invFun pq))
        (formalInterval p q ⊓ formalInterval r s) =
      FreeσFrame.lift (fun pq => f (invFun pq))
        (formalInterval (max p r) (min q s)) := by
  rw [lift_invComp_eq_comp f]
  rw [SigmaFrameHom.comp_apply, SigmaFrameHom.comp_apply]
  congr 1
  exact invFun_R1 p q r s

/-- `(fun pq => f (invFun pq))` respects R2 (overlap union). -/
private theorem invFun_comp_R2 (f : Reals →σ X) (p q r s : ℚ)
    (h₁ : p ≤ r) (h₂ : r < q) (h₃ : q ≤ s) :
    FreeσFrame.lift (fun pq => f (invFun pq))
        (formalInterval p q ⊔ formalInterval r s) =
      FreeσFrame.lift (fun pq => f (invFun pq)) (formalInterval p s) := by
  rw [lift_invComp_eq_comp f]
  rw [SigmaFrameHom.comp_apply, SigmaFrameHom.comp_apply]
  congr 1
  exact invFun_R2 p q r s h₁ h₂ h₃

/-- `(fun pq => f (invFun pq))` respects R3 (interpolation). -/
private theorem invFun_comp_R3 (f : Reals →σ X) (p q : ℚ) :
    FreeσFrame.lift (fun pq => f (invFun pq)) (formalInterval p q) =
      FreeσFrame.lift (fun pq => f (invFun pq))
        (SigmaCompleteLattice.σiSup (fun (b : RealGen) =>
          if p < b.1 ∧ b.1 < b.2 ∧ b.2 < q then FreeσFrame.unit b else ⊥)) := by
  rw [lift_invComp_eq_comp f]
  rw [SigmaFrameHom.comp_apply, SigmaFrameHom.comp_apply]
  congr 1
  exact invFun_R3 p q

/-- `(fun pq => f (invFun pq))` respects R4 (top), provided `f` is nowhere zero. -/
private theorem invFun_comp_R4 {f : Reals →σ X} (h : NowhereZero f) :
    FreeσFrame.lift (fun pq => f (invFun pq)) (⊤ : FreeσFrame RealGen) =
      FreeσFrame.lift (fun pq => f (invFun pq))
        (SigmaCompleteLattice.σiSup
          (fun (pq : RealGen) => FreeσFrame.unit pq)) := by
  rw [map_top, SigmaFrameHom.map_σiSup]
  -- LHS: ⊤_X. RHS: σiSup over pq of FreeσFrame.lift (...) (unit pq).
  simp_rw [FreeσFrame.lift_unit]
  -- RHS: σiSup over pq of f (invFun pq).
  rw [← SigmaFrameHom.map_σiSup]
  -- RHS: f (σiSup over pq of invFun pq) = f nonzero.
  exact h.symm

/-- All four relations are respected. -/
private theorem invFun_comp_respects {f : Reals →σ X} (h : NowhereZero f) :
    ∀ {x y : FreeσFrame RealGen}, Reals.relation x y →
      FreeσFrame.lift (fun pq => f (invFun pq)) x =
      FreeσFrame.lift (fun pq => f (invFun pq)) y := by
  intro x y hrel
  cases hrel with
  | R1 p q r s => exact invFun_comp_R1 f p q r s
  | R2 p q r s h₁ h₂ h₃ => exact invFun_comp_R2 f p q r s h₁ h₂ h₃
  | R3 p q => exact invFun_comp_R3 f p q
  | R4 => exact invFun_comp_R4 h

/-! ### `C.inv` definition and computation -/

/-- The pointfree multiplicative inverse: for nowhere-zero `f : C X`,
`C.inv f h : C X` represents the classical `1/f`. -/
noncomputable def inv (f : C X) (h : NowhereZero f) : C X :=
  Reals.lift (fun pq => f (invFun pq)) (invFun_comp_respects h)

/-- Computation on a generator: `(C.inv f h)(gen p q) = f (invFun (p, q))`. -/
@[simp] theorem inv_gen (f : C X) (h : NowhereZero f) (p q : ℚ) :
    inv f h (gen p q) = f (invFun (p, q)) :=
  Reals.lift_gen _ _ p q

end C

end Reals
