/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LocaleLean.Congruence.CongruenceFrame
import LocaleLean.SigmaSublocale.Dual
import LocaleLean.Congruence.Principal
import LocaleLean.Congruence.GeneralizedClosed

/-!
# Manuell Theorem 2.51 bridge: `𝔠L →σ (SigmaSublocale α)ᵒᵈ`

With `(SigmaSublocale α)ᵒᵈ` registered as a σ-frame (see
`LocaleLean/SigmaSublocale/Dual.lean`), the universal property of
`CongruenceFrame α` produces a σ-frame homomorphism

  `toSub : CongruenceFrame α →σ (SigmaSublocale α)ᵒᵈ`

sending `∇_a ↦ closedSub a` and `Δ_a ↦ openSub a`. This is the Thm 2.51 bridge
(as a σ-frame hom; the full Thm 2.51 goes on to identify 𝔠L with the lattice of
generalised-closed congruences, not yet formalized here).

The key ingredients are:

* `closedSubHom : α →σ (SigmaSublocale α)ᵒᵈ` — `closedSub` as a σ-frame hom on
  the dual. Preserves `⊓, ⊤, ⊥, σSup` on the dual because it takes `⊓` to `⊔`,
  `⊤` to `⊥`, `⊥` to `⊤`, and `σSup` to `sInf` on `SigmaSublocale α`.
* Complementarity `closedSub_inf_openSub` / `openSub_sup_closedSub` provides the
  `hinf`/`hsup` inputs of `CongruenceFrame.lift` (with the sign flip from the
  dual).
-/

universe u

open SigmaSublocale

namespace CongruenceFrame

variable {α : Type u} [SigmaFrame α] [DecidableEq α]

/-! ### `closedSub_top` (missing helper) -/

/-- `closedSub ⊤ = ⊥` in `SigmaSublocale α` (the closed sublocale of `⊤`
identifies everything, which is `⊥` in Simpson's order). -/
theorem closedSub_top : closedSub (⊤ : α) = ⊥ := by
  have h := openSub_inf_closedSub_eq_bot (⊤ : α)
  rwa [openSub_top, top_inf_eq] at h

/-! ### `closedSub` as a σ-frame hom into the dual -/

/-- `closedSub` as a σ-frame homomorphism `α →σ (SigmaSublocale α)ᵒᵈ`. -/
noncomputable def closedSubHom : α →σ (SigmaSublocale α)ᵒᵈ where
  toFun a := OrderDual.toDual (closedSub a)
  map_inf' a b := by
    -- `closedSub (a ⊓ b) = closedSub a ⊔ closedSub b` in the original, which
    -- is `closedSub a ⊓ closedSub b` in the dual.
    change OrderDual.toDual (closedSub (a ⊓ b)) =
      OrderDual.toDual (closedSub a) ⊓ OrderDual.toDual (closedSub b)
    rw [closedSub_inf]; rfl
  map_top' := by
    change OrderDual.toDual (closedSub (⊤ : α)) = ⊤
    rw [closedSub_top]; rfl
  map_bot' := by
    change OrderDual.toDual (closedSub (⊥ : α)) = ⊥
    rw [closedSub_bot]; rfl
  map_σSup' f := by
    -- `closedSub (σSup f) = iInf (closedSub ∘ f) = sInf (range …)` on the
    -- original; the dual σSup is defined as `toDual ∘ sInf ∘ range ∘ ofDual`.
    change
      OrderDual.toDual (closedSub (SigmaCompleteLattice.σSup f)) =
        SigmaCompleteLattice.σSup
          (fun n => OrderDual.toDual (closedSub (f n)))
    rw [closedSub_σSup_iInf, iInf_eq_sInf]
    -- Both sides are `toDual (sInf (range (closedSub ∘ f)))`.
    rfl

@[simp] theorem closedSubHom_apply (a : α) :
    closedSubHom a = OrderDual.toDual (closedSub a) := rfl

/-! ### The Thm 2.51 σ-frame hom -/

/-- Complementarity of `closedSub` and `openSub`, oriented for `lift`'s `hinf`
(in the dual, `⊓` is original `⊔`). -/
private theorem closedSub_inf_openSub_dual (a : α) :
    (closedSubHom a : (SigmaSublocale α)ᵒᵈ) ⊓
        OrderDual.toDual (openSub a) = ⊥ := by
  change OrderDual.toDual (closedSub a ⊔ openSub a) = ⊥
  rw [sup_comm, openSub_sup_closedSub]; rfl

/-- Complementarity oriented for `lift`'s `hsup` (in the dual, `⊔` is
original `⊓`). -/
private theorem closedSub_sup_openSub_dual (a : α) :
    (closedSubHom a : (SigmaSublocale α)ᵒᵈ) ⊔
        OrderDual.toDual (openSub a) = ⊤ := by
  change OrderDual.toDual (closedSub a ⊓ openSub a) = ⊤
  rw [inf_comm, openSub_inf_closedSub_eq_bot]; rfl

/-- **Manuell Theorem 2.51 (σ-frame hom direction).** The universal σ-frame hom
`CongruenceFrame α →σ (SigmaSublocale α)ᵒᵈ` sending `∇_a ↦ closedSub a`,
`Δ_a ↦ openSub a`. -/
noncomputable def toSub : CongruenceFrame α →σ (SigmaSublocale α)ᵒᵈ :=
  lift closedSubHom (fun a => OrderDual.toDual (openSub a))
    closedSub_inf_openSub_dual closedSub_sup_openSub_dual

@[simp] theorem toSub_nabla (a : α) :
    toSub (nabla a) = OrderDual.toDual (closedSub a) :=
  lift_nabla _ _ _ _ a

@[simp] theorem toSub_delta (a : α) :
    toSub (delta a) = OrderDual.toDual (openSub a) :=
  lift_delta _ _ _ _ a

end CongruenceFrame
