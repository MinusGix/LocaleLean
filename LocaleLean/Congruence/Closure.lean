/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LocaleLean.Congruence.GeneralizedClosed
import LocaleLean.SigmaIdealFrame
import LocaleLean.SigmaSublocale.Dual
import LocaleLean.SigmaFrameHom.RightAdjoint

/-!
# Manuell §2.6 cleanup — `∇̃_•` as a σ-frame hom and `cℓ` via right adjoint

`SigmaIdeal α →σ (SigmaSublocale α)ᵒᵈ` packaged from `generalizedClosed`,
together with the identification of `generalizedClosedStar` as its right
adjoint via `LocaleLean/SigmaFrameHom/RightAdjoint.lean` (step 2 of the
foundational layer).

The closure operator `cℓ = ∇̃_• ∘ (∇̃_•)_* : SigmaSublocale α → SigmaSublocale α`
already lives in `GeneralizedClosed.lean` as `genClosure` — here we just
re-derive it via the packaged adjunction so the bridge to Manuell's `cℓ` on
𝔠L is clean.

## Main results

* `generalizedClosed_top` — `∇̃_⊤ = ⊥` in `SigmaSublocale α`.
* `generalizedClosed_bot` — `∇̃_⊥ = ⊤`.
* `generalizedClosedHom : SigmaIdeal α →σ (SigmaSublocale α)ᵒᵈ` — Manuell's
  `∇̃_• : ℌ_κ L → 𝔠L` packaged as a σ-frame hom (target is the dual where the
  coframe `SigmaSublocale α` becomes a frame).
* `generalizedClosedHom_map_sSup` — preserves arbitrary `sSup` (Lemma 2.25's
  arbitrary-join preservation).
* `generalizedClosedStar_eq_rightAdjoint` — identifies our hand-built
  `generalizedClosedStar` with the abstract `SigmaFrameHom.rightAdjoint`.

## References

* Manuell, *Congruence frames of frames and κ-frames*, §2.6 (`cℓ`, `∂_•`),
  Lemma 2.25.
-/

universe u

open SigmaSublocale OrderDual

variable {α : Type u} [SigmaFrame α]

namespace SigmaIdeal

/-! ### Boundary cases of `generalizedClosed` -/

/-- `∇̃_⊥ = ⊤` (in `SigmaSublocale α`): the only generalised-closed congruence
of the trivial ideal is the identity. -/
@[simp] theorem generalizedClosed_bot :
    generalizedClosed (⊥ : SigmaIdeal α) = ⊤ := by
  apply le_antisymm le_top
  refine le_generalizedClosed ?_
  intro a ha
  rw [SigmaIdeal.mem_bot] at ha
  subst ha
  rw [closedSub_bot]

/-- `∇̃_⊤ = ⊥`: the generalised-closed congruence of the top ideal is the
empty sublocale. -/
@[simp] theorem generalizedClosed_top :
    generalizedClosed (⊤ : SigmaIdeal α) = ⊥ := by
  apply le_antisymm
  · -- `generalizedClosed ⊤ ≤ closedSub ⊤ = ⊥`.
    have := generalizedClosed_le_closedSub (I := (⊤ : SigmaIdeal α)) (a := ⊤)
      (SigmaIdeal.mem_top ⊤)
    rwa [show closedSub (⊤ : α) = ⊥ from by
      have h := openSub_inf_closedSub_eq_bot (⊤ : α)
      rwa [openSub_top, top_inf_eq] at h] at this
  · exact bot_le

/-- σSup version of `generalizedClosed_sSup` (countable case): on the dual side
the σSup in `(SigmaSublocale α)ᵒᵈ` agrees with `toDual ∘ generalizedClosed`
applied to `σSup f`. -/
theorem generalizedClosed_σSup_dual (f : ℕ → SigmaIdeal α) :
    OrderDual.toDual (generalizedClosed (SigmaCompleteLattice.σSup f)) =
      SigmaCompleteLattice.σSup
        (fun n => (OrderDual.toDual (generalizedClosed (f n)) : (SigmaSublocale α)ᵒᵈ)) := by
  show OrderDual.toDual (generalizedClosed (sSup (Set.range f))) = _
  rw [generalizedClosed_sSup]
  -- σSup on the dual unfolds to `toDual (sInf (range (ofDual ∘ ·)))`.
  -- After `ofDual ∘ toDual ∘ generalizedClosed = generalizedClosed`, range = image.
  show OrderDual.toDual (SigmaSublocale.sInf (generalizedClosed '' Set.range f)) =
    OrderDual.toDual (SigmaSublocale.sInf (Set.range (fun n => generalizedClosed (f n))))
  rw [show generalizedClosed '' Set.range f =
        Set.range (fun n => generalizedClosed (f n))
        from (Set.range_comp generalizedClosed f).symm]

/-! ### `generalizedClosed` packaged as a σ-frame hom into the dual -/

/-- `∇̃_• : ℌ_κ L →σ (SigmaSublocale α)ᵒᵈ` — Manuell's σ-frame embedding of
σ-ideals into σ-congruences (target dualized so that congruence-meets become
joins). -/
noncomputable def generalizedClosedHom : SigmaIdeal α →σ (SigmaSublocale α)ᵒᵈ where
  toFun I := OrderDual.toDual (generalizedClosed I)
  map_inf' I J := by
    -- ⊓ in dual = ⊔ in original. Use generalizedClosed_inf (Lemma 2.25).
    change OrderDual.toDual (generalizedClosed (I ⊓ J)) =
      OrderDual.toDual (generalizedClosed I) ⊓ OrderDual.toDual (generalizedClosed J)
    rw [generalizedClosed_inf]
    rfl
  map_top' := by
    change OrderDual.toDual (generalizedClosed (⊤ : SigmaIdeal α)) = ⊤
    rw [generalizedClosed_top]; rfl
  map_bot' := by
    change OrderDual.toDual (generalizedClosed (⊥ : SigmaIdeal α)) = ⊥
    rw [generalizedClosed_bot]; rfl
  map_σSup' f := generalizedClosed_σSup_dual f

@[simp] theorem generalizedClosedHom_apply (I : SigmaIdeal α) :
    generalizedClosedHom I = OrderDual.toDual (generalizedClosed I) := rfl

/-- `generalizedClosedHom` preserves arbitrary `sSup` — this is Manuell's
Lemma 2.25 arbitrary-join preservation. -/
theorem generalizedClosedHom_map_sSup (S : Set (SigmaIdeal α)) :
    generalizedClosedHom (sSup S) =
      (SupSet.sSup
        ((generalizedClosedHom : SigmaIdeal α → (SigmaSublocale α)ᵒᵈ) '' S)
        : (SigmaSublocale α)ᵒᵈ) := by
  show OrderDual.toDual (generalizedClosed (sSup S)) = _
  rw [generalizedClosed_sSup]
  -- sSup on `(SigmaSublocale α)ᵒᵈ` (CompleteLattice via OrderDual) is `toDual ∘ sInf ∘ ofDual ''`.
  -- After unfolding, both sides are `toDual (SigmaSublocale.sInf (generalizedClosed '' S))`.
  rfl

/-! ### Identification with the abstract right adjoint -/

/-- Our hand-built `generalizedClosedStar` (right adjoint of `generalizedClosed`)
matches the abstract `SigmaFrameHom.rightAdjoint` from
`LocaleLean/SigmaFrameHom/RightAdjoint.lean`. -/
theorem generalizedClosedStar_eq_rightAdjoint (C : SigmaSublocale α) :
    generalizedClosedStar C =
      generalizedClosedHom.rightAdjoint (OrderDual.toDual C) := by
  -- Both sides equal `sSup {I | C ≤ generalizedClosed I}` — the LHS by definition,
  -- the RHS after unfolding `generalizedClosedHom` and the dual `≤`.
  show sSup {I | C ≤ generalizedClosed I} =
    sSup {I | generalizedClosedHom I ≤ OrderDual.toDual C}
  congr 1

end SigmaIdeal
