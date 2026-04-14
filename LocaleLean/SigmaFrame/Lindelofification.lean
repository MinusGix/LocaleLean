/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LocaleLean.SigmaFrame.Lindelof
import LocaleLean.SigmaFrameHom.RightAdjoint
import Mathlib.Order.Hom.CompleteLattice

/-!
# Manuell §4.2 — Lindelöfication (start)

Manuell §4.2's main results connect the σ-frame congruences `ℂ_{ℵ₁} L` of a
frame `L` to the frame congruences `ℂL` via a Lindelöfication construction.

This file builds the foundational piece **Lemma 4.17**:

  *A frame `L` is hereditarily κ-Lindelöf iff every element of `L` is
  κ-Lindelöf.*

For κ = ℵ₁ (our σ-case): "hereditarily Lindelöf" means every quotient frame
is Lindelöf. The key ingredient is the right adjoint `f_*` of a surjective
frame hom: surjectivity gives `f ∘ f_* = id`, so a Lindelöf cover of `b ∈ α`
transports to a countable subcover of `f b ∈ β`.

Subsequent results in §4.2 (Lemma 4.18 ℂL Lindelöf characterization, Lemma
4.27 cozero of ℂ_{ℵ₁}L, Thm 4.21 universal Lindelöfication) require the full
sublocale lattice `ℂL` of a *frame* (closure under arbitrary joins of
relations) which we have only at the σ-level. They're flagged as TODO.

## References

* Manuell, *Congruence frames of frames and κ-frames*, §4.2.
-/

universe u v

variable {α : Type u} {β : Type v}

/-! ### Right adjoint of a surjective frame hom -/

namespace FrameHom

variable [CompleteLattice α] [CompleteLattice β]

/-- Right adjoint `f_*(y) := sSup {x | f x ≤ y}` of a frame hom `f`. -/
noncomputable def rightAdjoint (f : FrameHom α β) (y : β) : α :=
  sSup {x : α | f x ≤ y}

theorem map_sSup (f : FrameHom α β) (S : Set α) :
    f (sSup S) = sSup (f '' S) := f.map_sSup' S

theorem monotone (f : FrameHom α β) : Monotone f := by
  intro a b hab
  have : a ⊓ b = a := inf_eq_left.mpr hab
  calc f a = f (a ⊓ b) := by rw [this]
    _ = f a ⊓ f b := InfHomClass.map_inf f a b
    _ ≤ f b := inf_le_right

/-- Galois unit: `f x ≤ y → x ≤ f_* y`. -/
theorem le_rightAdjoint (f : FrameHom α β) {x : α} {y : β} (h : f x ≤ y) :
    x ≤ f.rightAdjoint y :=
  le_sSup (s := {z | f z ≤ y}) h

/-- Galois counit: `f (f_* y) ≤ y`. -/
theorem map_rightAdjoint_le (f : FrameHom α β) (y : β) :
    f (f.rightAdjoint y) ≤ y := by
  rw [rightAdjoint, f.map_sSup]
  exact sSup_le (by rintro _ ⟨z, hz, rfl⟩; exact hz)

/-- For a surjective frame hom, the counit is an equality: `f ∘ f_* = id`. -/
theorem map_rightAdjoint (f : FrameHom α β) (hsurj : Function.Surjective f)
    (y : β) : f (f.rightAdjoint y) = y := by
  refine le_antisymm (f.map_rightAdjoint_le y) ?_
  obtain ⟨x, rfl⟩ := hsurj y
  exact f.monotone (le_rightAdjoint f le_rfl)

end FrameHom

/-! ### Lemma 4.17: hereditarily Lindelöf ↔ every element Lindelöf -/

/-- A frame is *hereditarily Lindelöf* if every (frame-quotient) image under a
surjective frame hom is Lindelöf. -/
def IsHereditarilyLindelof (α : Type u) [Order.Frame α] : Prop :=
  ∀ {β : Type u} [Order.Frame β] (f : FrameHom α β),
    Function.Surjective f → IsLindelof β

/-- **Manuell Lemma 4.17 (forward direction).** If every element of `α` is
Lindelöf, then `α` is hereditarily Lindelöf.

Proof: for a surjective frame hom `f : α → β` and a cover `⊤_β ≤ sSup S` in
`β`, lift to `b := sSup (f_* '' S)` in `α`. Since `b` is Lindelöf, it has a
countable subcover; forwarding via `f ∘ f_* = id` (surjectivity) gives a
countable subcover of `S` in `β`. -/
theorem isHereditarilyLindelof_of_forall_isLindelofElem
    [Order.Frame α] (h : ∀ a : α, IsLindelofElem a) :
    IsHereditarilyLindelof α := by
  intro β _ f hsurj S hcover
  -- Lift `S` to `α` via the right adjoint and cover the resulting `b`.
  let b : α := sSup (f.rightAdjoint '' S)
  have hfb : f b = sSup S := by
    show f (sSup (f.rightAdjoint '' S)) = sSup S
    rw [f.map_sSup]
    congr 1
    ext y
    refine ⟨?_, fun hy => ⟨f.rightAdjoint y,
      ⟨y, hy, rfl⟩, f.map_rightAdjoint hsurj y⟩⟩
    rintro ⟨_, ⟨z, hzS, rfl⟩, rfl⟩
    rw [f.map_rightAdjoint hsurj]; exact hzS
  -- `b` is Lindelöf by hypothesis; trivially `b ≤ sSup (f_* '' S)`.
  obtain ⟨T, hTsub, hTcount, hT⟩ :=
    h b (f.rightAdjoint '' S) le_rfl
  refine ⟨f '' T, ?_, hTcount.image _, ?_⟩
  · -- `f t ∈ S` for each `t ∈ T ⊆ f_* '' S`.
    rintro _ ⟨t, htT, rfl⟩
    obtain ⟨y, hyS, rfl⟩ := hTsub htT
    rw [f.map_rightAdjoint hsurj]
    exact hyS
  · -- `⊤ ≤ sSup S = f b ≤ f (sSup T) = sSup (f '' T)`.
    calc (⊤ : β) ≤ sSup S := hcover
      _ = f b := hfb.symm
      _ ≤ f (sSup T) := f.monotone hT
      _ = sSup (f '' T) := f.map_sSup T

-- TODO: reverse direction `IsHereditarilyLindelof → ∀ a, IsLindelofElem a`.
-- Manuell uses the open sublocale `↓a ≅ α/Δ_a` which is Lindelöf by hypothesis;
-- needs `↓a` as a frame quotient with a surjective frame hom from `α`. We
-- have neither generic open-sublocale frames nor the corresponding `FrameHom`
-- yet, so this direction is left as future work.
