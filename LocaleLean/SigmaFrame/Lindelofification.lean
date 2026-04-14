/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LocaleLean.SigmaFrame.Lindelof
import LocaleLean.SigmaFrameHom.RightAdjoint
import Mathlib.Order.Hom.CompleteLattice
import Mathlib.Order.LatticeIntervals
import Mathlib.Order.CompleteLatticeIntervals

open Frame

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

/-! ### Open-sublocale frame `↓a` and Lemma 4.17 reverse direction -/

namespace Set.Iic

variable [Order.Frame α] {a : α}

/-- The open sublocale `↓a` is a frame: the inf/sSup structure inherited from
`α` satisfies frame distributivity, since coercion to `α` preserves `⊓` and
`sSup` (up to image). -/
instance instOrderFrame : Order.Frame (Set.Iic a) :=
  Order.Frame.ofMinimalAxioms
    { inf_sSup_le_iSup_inf := fun x s => by
        refine Subtype.coe_le_coe.mp ?_
        rw [Set.Iic.coe_inf, Set.Iic.coe_sSup, inf_sSup_eq]
        refine iSup₂_le ?_
        rintro _ ⟨b, hb, rfl⟩
        have hle : (x ⊓ b : Set.Iic a) ≤ ⨆ c ∈ s, x ⊓ c :=
          le_iSup₂ (f := fun c (_ : c ∈ s) => x ⊓ c) b hb
        have hcoe : ((x ⊓ b : Set.Iic a) : α) = (x : α) ⊓ (b : α) := Set.Iic.coe_inf
        rw [← hcoe]
        exact Subtype.coe_le_coe.mpr hle }

/-- Restriction map `α → ↓a` sending `b ↦ b ⊓ a`. This is the canonical
surjective frame hom onto the open sublocale. -/
def restrict (a : α) (b : α) : Set.Iic a := ⟨b ⊓ a, inf_le_right⟩

@[simp] theorem restrict_val (b : α) : (restrict a b : α) = b ⊓ a := rfl

theorem restrict_surjective : Function.Surjective (restrict a) := by
  rintro ⟨y, hy⟩
  exact ⟨y, Subtype.ext (inf_eq_left.mpr hy)⟩

/-- `α →fr ↓a`, the restriction frame hom. -/
def restrictHom (a : α) : FrameHom α (Set.Iic a) where
  toFun := restrict a
  map_inf' b c := by
    apply Subtype.ext
    rw [Set.Iic.coe_inf]
    change (b ⊓ c) ⊓ a = (b ⊓ a) ⊓ (c ⊓ a)
    grind
  map_top' := by
    apply Subtype.ext
    rw [Set.Iic.coe_top]
    change (⊤ : α) ⊓ a = a
    exact top_inf_eq a
  map_sSup' S := by
    apply Subtype.ext
    rw [Set.Iic.coe_sSup, ← Set.image_comp]
    change sSup S ⊓ a = sSup ((fun b : α => b ⊓ a) '' S)
    rw [sSup_image, sSup_inf_eq]

theorem restrictHom_surjective : Function.Surjective (restrictHom a) :=
  restrict_surjective

end Set.Iic

/-- **Manuell Lemma 4.17 (reverse direction).** A hereditarily Lindelöf frame
has every element Lindelöf.

Proof: apply the hereditary hypothesis to the surjective frame hom
`restrictHom : α →fr ↓a`, obtaining `IsLindelof ↓a`. A cover `a ≤ sSup S`
in `α` restricts to a cover `⊤ ≤ sSup (restrict a '' S)` in `↓a`; extract
a countable subcover, pull back through `restrict a` by choice. -/
theorem IsHereditarilyLindelof.forall_isLindelofElem
    [Order.Frame α] (h : IsHereditarilyLindelof α) :
    ∀ a : α, IsLindelofElem a := by
  classical
  intro a S hS
  -- The open sublocale ↓a is Lindelöf by the hereditary hypothesis.
  have hLind : IsLindelof (Set.Iic a) :=
    h (Set.Iic.restrictHom a) Set.Iic.restrictHom_surjective
  -- The image `restrict a '' S` covers `⊤_{↓a}` in ↓a.
  have hcover : (⊤ : Set.Iic a) ≤ sSup (Set.Iic.restrict a '' S) := by
    refine Subtype.coe_le_coe.mp ?_
    rw [Set.Iic.coe_top, Set.Iic.coe_sSup, ← Set.image_comp]
    change a ≤ sSup ((fun b : α => b ⊓ a) '' S)
    rw [sSup_image, ← sSup_inf_eq]
    calc a = a ⊓ a := (inf_idem a).symm
      _ ≤ sSup S ⊓ a := inf_le_inf_right a hS
  obtain ⟨T, hTsub, hTcount, hT⟩ := hLind _ hcover
  -- Pick, for each p : ↥T, a preimage ψ p ∈ S with restrict a (ψ p) = p.1.
  have hpre : ∀ p : ↥T, ∃ b ∈ S, Set.Iic.restrict a b = p.1 := by
    rintro ⟨t, ht⟩; exact hTsub ht
  choose ψ hψS hψeq using hpre
  have : Countable ↥T := hTcount.to_subtype
  refine ⟨Set.range ψ, ?_, Set.countable_range ψ, ?_⟩
  · rintro _ ⟨p, rfl⟩; exact hψS p
  · -- a ≤ sSup (range ψ)
    have hval : a ≤ sSup ((↑) '' T : Set α) := by
      have hle : ((⊤ : Set.Iic a) : α) ≤ ((sSup T : Set.Iic a) : α) :=
        Subtype.coe_le_coe.mpr hT
      rw [Set.Iic.coe_top, Set.Iic.coe_sSup] at hle
      exact hle
    refine hval.trans (sSup_le ?_)
    rintro _ ⟨t, ht, rfl⟩
    -- t = restrict a (ψ ⟨t,ht⟩), so t.val = ψ ⟨t,ht⟩ ⊓ a ≤ ψ ⟨t,ht⟩ ∈ range ψ
    have heq : (t : α) = ψ ⟨t, ht⟩ ⊓ a := by
      have := congrArg Subtype.val (hψeq ⟨t, ht⟩)
      simpa [Set.Iic.restrict_val] using this.symm
    rw [heq]
    exact (inf_le_left).trans (le_sSup ⟨⟨t, ht⟩, rfl⟩)

/-- **Manuell Lemma 4.17.** A frame is hereditarily Lindelöf iff every element
is Lindelöf. -/
theorem isHereditarilyLindelof_iff_forall_isLindelofElem [Order.Frame α] :
    IsHereditarilyLindelof α ↔ ∀ a : α, IsLindelofElem a :=
  ⟨IsHereditarilyLindelof.forall_isLindelofElem,
   isHereditarilyLindelof_of_forall_isLindelofElem⟩
