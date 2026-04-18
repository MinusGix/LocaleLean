/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LocaleLean.Reals.Min
import LocaleLean.Reals.Neg

/-!
# Pointfree binary maximum on 𝔏(ℝ) — via negation duality

The classical identity `max(x, y) = -min(-x, -y)` lifts pointfreely:
`maxHom = negPair ∘ minHom ∘ Reals.neg`, where `negPair : Reals ⊗σ Reals →σ
Reals ⊗σ Reals` is the σ-frame endomorphism induced by `neg` on each tensor
factor (i.e., the "preimage of neg×neg : ℝ × ℝ → ℝ × ℝ"). Reusing `minHom`
this way avoids reproving the four Banaschewski–Mulvey relations.

## Main definitions

* `Reals.negPair : Reals ⊗σ Reals →σ Reals ⊗σ Reals` — the tensor
  endomorphism induced by `neg` on each factor.
* `Reals.maxHom : Reals →σ Reals ⊗σ Reals` — pointfree maximum.

## Main results

* `Reals.negPair_tmul` — `negPair (a ⊗ b) = neg a ⊗ neg b`.
* `Reals.lift_comp_negPair` — `(Tensor.lift f g).comp negPair =
  Tensor.lift (f.comp neg) (g.comp neg)`.
-/

universe u

open SigmaFrame
open scoped SigmaFrame

namespace Reals

/-! ### `negPair` — the `neg ⊗ neg` σ-frame hom on the tensor product -/

/-- The σ-frame endomorphism on `Reals ⊗σ Reals` induced by negation on each
factor. Defined via the tensor universal property: `inl a ↦ inl (neg a)` and
`inr b ↦ inr (neg b)`. Classically the preimage hom of
`neg × neg : ℝ × ℝ → ℝ × ℝ`. -/
noncomputable def negPair : Reals ⊗σ Reals →σ Reals ⊗σ Reals :=
  SigmaFrame.Tensor.lift
    ((SigmaFrame.Tensor.inl : Reals →σ Reals ⊗σ Reals).comp Reals.neg)
    ((SigmaFrame.Tensor.inr : Reals →σ Reals ⊗σ Reals).comp Reals.neg)

@[simp] theorem negPair_inl (a : Reals) :
    negPair ((SigmaFrame.Tensor.inl : Reals →σ Reals ⊗σ Reals) a) =
      SigmaFrame.Tensor.inl (Reals.neg a) := by
  change SigmaFrame.Tensor.lift _ _ _ = _
  rw [SigmaFrame.Tensor.lift_inl]; rfl

@[simp] theorem negPair_inr (b : Reals) :
    negPair ((SigmaFrame.Tensor.inr : Reals →σ Reals ⊗σ Reals) b) =
      SigmaFrame.Tensor.inr (Reals.neg b) := by
  change SigmaFrame.Tensor.lift _ _ _ = _
  rw [SigmaFrame.Tensor.lift_inr]; rfl

@[simp] theorem negPair_tmul (a b : Reals) :
    negPair (SigmaFrame.Tensor.tmul a b) =
      SigmaFrame.Tensor.tmul (Reals.neg a) (Reals.neg b) := by
  rw [SigmaFrame.Tensor.tmul_def, SigmaFrameHom.map_inf, negPair_inl, negPair_inr]
  rfl

/-- Lifting commutes with `negPair`: `(Tensor.lift f g).comp negPair =
Tensor.lift (f.comp neg) (g.comp neg)`. The key duality lemma — pulling back
via `negPair` on the source side equals pre-composing each component with `neg`. -/
theorem lift_comp_negPair {X : Type u} [SigmaFrame X] (f g : Reals →σ X) :
    (SigmaFrame.Tensor.lift f g).comp negPair =
      SigmaFrame.Tensor.lift (f.comp Reals.neg) (g.comp Reals.neg) := by
  apply SigmaFrame.Tensor.hom_ext
  · intro a
    rw [SigmaFrameHom.comp_apply, negPair_inl, SigmaFrame.Tensor.lift_inl,
        SigmaFrame.Tensor.lift_inl, SigmaFrameHom.comp_apply]
  · intro b
    rw [SigmaFrameHom.comp_apply, negPair_inr, SigmaFrame.Tensor.lift_inr,
        SigmaFrame.Tensor.lift_inr, SigmaFrameHom.comp_apply]

/-! ### `maxHom` via duality -/

/-- Pointfree maximum on 𝔏(ℝ): `maxHom := negPair ∘ minHom ∘ Reals.neg`.
Classically encodes the identity `max(x, y) = -min(-x, -y)`. -/
noncomputable def maxHom : Reals →σ Reals ⊗σ Reals :=
  negPair.comp (minHom.comp Reals.neg)

theorem maxHom_apply (a : Reals) :
    maxHom a = negPair (minHom (Reals.neg a)) := by
  change (negPair.comp (minHom.comp Reals.neg)) a = _
  rw [SigmaFrameHom.comp_apply, SigmaFrameHom.comp_apply]

@[simp] theorem maxHom_gen (p q : ℚ) :
    maxHom (gen p q) = negPair (minFun (-q, -p)) := by
  rw [maxHom_apply, Reals.neg_gen, minHom_gen]

end Reals
