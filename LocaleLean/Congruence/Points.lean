/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LocaleLean.Point
import LocaleLean.Congruence.CongruenceFrame

/-!
# Points of `CongruenceFrame α` ≅ Points of `α`

The universal property of `CongruenceFrame α` (Manuell Def 2.46) plus the fact
that `Prop` is Boolean (every element has a unique complement) gives a natural
bijection `Point (CongruenceFrame α) ≃ Point α`:

* **Restriction** `π : 𝔠L →σ Prop ↦ π ∘ nablaHom : L →σ Prop`.
* **Extension** `φ : L →σ Prop ↦ lift φ (¬ φ ·) : 𝔠L →σ Prop`,
  using `(¬ ·)` as the pointwise complement of `φ` in the Boolean target.

This is the missing piece for Lemma 4.9: prime elements of `𝔠L` correspond to
σ-frame homs `𝔠L → Prop`, which by this bijection correspond to σ-frame homs
`L → Prop`, which by `Point.kernelEquiv` correspond to prime σ-ideals of `L`.

## References

* Manuell, *Congruence frames of frames and κ-frames*, Lemma 2.48 (universal
  property of `𝔠L`); Lemma 4.9 (the eventual application).
-/

universe u

namespace CongruenceFrame

variable {α : Type u} [SigmaFrame α] [DecidableEq α]

/-! ### Restriction `Point 𝔠L → Point L` -/

/-- Restriction of a point of `𝔠L` along `nablaHom : α →σ 𝔠L`. -/
noncomputable def restrictPoint (π : Point (CongruenceFrame α)) : Point α :=
  π.comp nablaHom

@[simp] theorem restrictPoint_apply (π : Point (CongruenceFrame α)) (a : α) :
    restrictPoint π a = π (nabla a) := rfl

/-! ### Extension `Point L → Point 𝔠L` via the universal property -/

/-- The complementary function `(¬ φ ·) : α → Prop` paired with `φ : Point α`
satisfies the disjoint/codisjoint conditions in `Prop`. -/
private theorem comp_inf (φ : Point α) (a : α) : φ a ⊓ (¬ φ a) = ⊥ := by
  apply propext
  exact ⟨fun ⟨h, hn⟩ => hn h, False.elim⟩

private theorem comp_sup (φ : Point α) (a : α) : φ a ⊔ (¬ φ a) = ⊤ := by
  apply propext
  refine ⟨fun _ => trivial, fun _ => ?_⟩
  classical exact em (φ a)

/-- Extension of a point of `L` to a point of `𝔠L` via the universal property,
sending `∇_a ↦ φ a` and `Δ_a ↦ ¬ φ a`. -/
noncomputable def extendPoint (φ : Point α) : Point (CongruenceFrame α) :=
  lift φ (fun a => ¬ φ a) (comp_inf φ) (comp_sup φ)

@[simp] theorem extendPoint_nabla (φ : Point α) (a : α) :
    extendPoint φ (nabla a) = φ a :=
  lift_nabla _ _ _ _ a

@[simp] theorem extendPoint_delta (φ : Point α) (a : α) :
    extendPoint φ (delta a) = ¬ φ a :=
  lift_delta _ _ _ _ a

/-! ### Round-trip equalities -/

theorem restrictPoint_extendPoint (φ : Point α) :
    restrictPoint (extendPoint φ) = φ := by
  ext a
  rw [restrictPoint_apply, extendPoint_nabla]

theorem extendPoint_restrictPoint (π : Point (CongruenceFrame α)) :
    extendPoint (restrictPoint π) = π := by
  -- Apply uniqueness of `lift`: any σ-frame hom out of `𝔠L` matching `(restrictPoint π)`
  -- on `nabla` and `(¬ restrictPoint π ·)` on `delta` must equal `extendPoint`.
  symm
  refine lift_unique _ _ _ _ π (fun a => ?_) (fun a => ?_)
  · rfl
  · -- `π (delta a) = ¬ π (nabla a)`. In `Prop` (Boolean), this follows from
    -- `nabla a ⊓ delta a = ⊥` and `nabla a ⊔ delta a = ⊤`.
    apply propext
    constructor
    · intro hd hn
      have hbot : π (nabla a ⊓ delta a) = ⊥ := by
        rw [nabla_inf_delta]; exact π.map_bot
      rw [π.map_inf] at hbot
      exact (hbot.le ⟨hn, hd⟩).elim
    · intro hn
      have htop : π (nabla a ⊔ delta a) = ⊤ := by
        rw [nabla_sup_delta]; exact π.map_top
      rw [π.map_sup] at htop
      have : (⊤ : Prop) := trivial
      rw [← htop] at this
      rcases this with h | h
      · exact (hn h).elim
      · exact h

/-- **Bijection: `Point (CongruenceFrame α) ≃ Point α`**. The universal property
of `𝔠L` plus Booleanness of `Prop` make σ-frame homs out of `𝔠L` to `Prop`
correspond to σ-frame homs out of `L`. -/
noncomputable def pointEquiv : Point (CongruenceFrame α) ≃ Point α where
  toFun := restrictPoint
  invFun := extendPoint
  left_inv := extendPoint_restrictPoint
  right_inv := restrictPoint_extendPoint

/-- **Composing `pointEquiv` with `Point.kernelEquiv`** yields the bijection at
the heart of Manuell Lemma 4.9: σ-frame homs `𝔠L → Prop` correspond bijectively
to prime σ-ideals of `L`.

Manuell's statement is "prime *elements* of `𝔠L`" rather than σ-frame homs;
those agree in the standard frame-theoretic sense (a prime element `p` ↔ the
frame hom sending `x ≤ p` to `⊥` and the rest to `⊤`), but our σ-frame
`CongruenceFrame α` is not in general a complete lattice, so we phrase the
result via `Point` to remain on solid σ-frame ground. -/
noncomputable def primeIdealEquiv :
    Point (CongruenceFrame α) ≃ {P : SigmaIdeal α // P.IsPrime} :=
  pointEquiv.trans Point.kernelEquiv

end CongruenceFrame
