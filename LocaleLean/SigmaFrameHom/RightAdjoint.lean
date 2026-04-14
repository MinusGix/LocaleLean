/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LocaleLean.SigmaFrameHom

/-!
# Right adjoints of σ-frame homomorphisms (Manuell §1.3)

A monotone map between complete lattices has a right adjoint iff it preserves
arbitrary joins. σ-frame homomorphisms preserve only countable joins, so they
do not generally have right adjoints. However, when the source is a frame
(complete lattice) and the σ-frame hom *also* preserves arbitrary `sSup` (i.e.
is in addition a frame homomorphism), the standard formula

  `f_*(y) = sSup {x | f x ≤ y}`

defines a right adjoint and yields a `GaloisConnection`.

Manuell uses this in two key constructions:

* The closure operator `cℓ = ∇̃_• ∘ (∇̃_•)_* : 𝔠L → 𝔠L`, where
  `∇̃_• : ℌ_κ L → 𝔠L` is sup-preserving as a frame map.
* The clear congruence `∂_I = cℓ(∇̃_I)`.

We expose:

* `rightAdjoint f y := sSup {x | f x ≤ y}` for a σ-frame hom `f` whose source
  is a `Order.Frame`.
* `le_rightAdjoint` — the easy direction of the Galois adjunction, holding
  unconditionally.
* `galoisConnection_of_sSup_preserving` — the full Galois connection when `f`
  preserves arbitrary `sSup`.

Both `Order.Frame.toSigmaFrame` and our `SigmaIdealFrame` make
`Order.Frame` ⇒ `SigmaFrame` available without manual coercion.

## References

* Manuell, *Congruence frames of frames and κ-frames*, §1.3.
-/

universe u v

namespace SigmaFrameHom

variable {α : Type u} {β : Type v}

/-! ### The candidate right adjoint -/

/-- `f_*(y) := sSup {x | f x ≤ y}` — the candidate right adjoint of a σ-frame hom
`f : α →σ β`, when the source `α` is a frame. -/
def rightAdjoint [Order.Frame α] [SigmaFrame β]
    (f : α →σ β) (y : β) : α :=
  sSup {x | f x ≤ y}

theorem rightAdjoint_def [Order.Frame α] [SigmaFrame β]
    (f : α →σ β) (y : β) :
    f.rightAdjoint y = sSup {x : α | f x ≤ y} := rfl

/-- The "easy" half of the Galois connection: if `f x ≤ y` then `x ≤ f_* y`.
This holds for any σ-frame hom whose source is a frame — no extra
`sSup`-preservation hypothesis. -/
theorem le_rightAdjoint [Order.Frame α] [SigmaFrame β]
    {f : α →σ β} {x : α} {y : β} (hxy : f x ≤ y) :
    x ≤ f.rightAdjoint y :=
  le_sSup (s := {z : α | f z ≤ y}) hxy

/-- `f_*` is monotone. -/
theorem rightAdjoint_mono [Order.Frame α] [SigmaFrame β]
    (f : α →σ β) : Monotone f.rightAdjoint := fun _ _ hyy' =>
  sSup_le_sSup (fun (_ : α) (hx : _ ≤ _) => le_trans hx hyy')

/-! ### Galois connection when `f` preserves arbitrary `sSup` -/

/-- If `f : α →σ β` preserves arbitrary `sSup`, then `f` and `f.rightAdjoint`
form a Galois connection. -/
theorem galoisConnection_of_sSup_preserving
    [Order.Frame α] [Order.Frame β]
    (f : α →σ β) (h : ∀ S : Set α, f (sSup S) = sSup (f '' S)) :
    GaloisConnection (f : α → β) f.rightAdjoint := by
  intro x y
  refine ⟨fun hxy => le_rightAdjoint hxy, fun hxy => ?_⟩
  calc f x ≤ f (f.rightAdjoint y) := f.monotone hxy
    _ = sSup (f '' {z : α | f z ≤ y}) := h _
    _ ≤ y := sSup_le (by
        rintro b ⟨z, (hz : f z ≤ y), rfl⟩
        exact hz)

/-- Counit of the Galois connection: `f (f_* y) ≤ y`. -/
theorem map_rightAdjoint_le [Order.Frame α] [Order.Frame β]
    (f : α →σ β) (h : ∀ S : Set α, f (sSup S) = sSup (f '' S)) (y : β) :
    f (f.rightAdjoint y) ≤ y :=
  (galoisConnection_of_sSup_preserving f h).l_u_le y

/-- Unit of the Galois connection: `x ≤ f_* (f x)`. -/
theorem le_rightAdjoint_map [Order.Frame α] [Order.Frame β]
    (f : α →σ β) (h : ∀ S : Set α, f (sSup S) = sSup (f '' S)) (x : α) :
    x ≤ f.rightAdjoint (f x) :=
  (galoisConnection_of_sSup_preserving f h).le_u_l x

/-! ### Standard right-adjoint lemmas

These hold for `rightAdjoint` of any σ-frame hom from a frame source, since
`rightAdjoint y = sSup {x | f x ≤ y}` is always well-defined. The `⊤` and
meet/`sInf` preservation laws do not require full `sSup`-preservation of `f`:
`⊤` preservation is immediate from `f ⊤ = ⊤`, and meet preservation follows
from `rightAdjoint` being a right adjoint to `f` on the full lattice whenever
`f` preserves finite meets (which it does as a σ-frame hom). However, the
cleanest formulation uses the Galois connection, so we state them under the
same `sSup`-preservation hypothesis. -/

@[simp] theorem rightAdjoint_top [Order.Frame α] [SigmaFrame β]
    (f : α →σ β) : f.rightAdjoint ⊤ = ⊤ :=
  top_unique <| le_rightAdjoint (by simp : f ⊤ ≤ ⊤)

/-- Right adjoints preserve binary meets. -/
theorem rightAdjoint_inf [Order.Frame α] [Order.Frame β]
    (f : α →σ β) (h : ∀ S : Set α, f (sSup S) = sSup (f '' S)) (y₁ y₂ : β) :
    f.rightAdjoint (y₁ ⊓ y₂) = f.rightAdjoint y₁ ⊓ f.rightAdjoint y₂ :=
  (galoisConnection_of_sSup_preserving f h).u_inf

/-- Right adjoints preserve arbitrary infima. -/
theorem rightAdjoint_sInf [Order.Frame α] [Order.Frame β]
    (f : α →σ β) (h : ∀ S : Set α, f (sSup S) = sSup (f '' S)) (S : Set β) :
    f.rightAdjoint (sInf S) = ⨅ y ∈ S, f.rightAdjoint y :=
  (galoisConnection_of_sSup_preserving f h).u_sInf

/-- Right adjoints preserve indexed infima. -/
theorem rightAdjoint_iInf [Order.Frame α] [Order.Frame β]
    (f : α →σ β) (h : ∀ S : Set α, f (sSup S) = sSup (f '' S))
    {ι : Sort*} (g : ι → β) :
    f.rightAdjoint (⨅ i, g i) = ⨅ i, f.rightAdjoint (g i) :=
  (galoisConnection_of_sSup_preserving f h).u_iInf

end SigmaFrameHom

/-! ## `FrameHom` wrapper

A `FrameHom α β` between frames preserves arbitrary `sSup`, so its right
adjoint Galois connection holds unconditionally. We package this as a
convenience layer over `SigmaFrameHom.rightAdjoint`. -/

namespace FrameHom

variable {α : Type u} {β : Type v} [Order.Frame α] [Order.Frame β]

/-- The right adjoint of a frame hom: `f_*(y) = sSup {x | f x ≤ y}`. -/
def rightAdjoint (f : FrameHom α β) (y : β) : α :=
  (SigmaFrameHom.ofFrameHom f).rightAdjoint y

theorem rightAdjoint_def (f : FrameHom α β) (y : β) :
    f.rightAdjoint y = sSup {x : α | f x ≤ y} := rfl

/-- A frame hom preserves arbitrary `sSup` (as the image-sup form needed by
the σ-frame-hom Galois lemmas). -/
theorem map_sSup_image (f : FrameHom α β) (S : Set α) :
    (SigmaFrameHom.ofFrameHom f : α → β) (sSup S) =
      sSup ((SigmaFrameHom.ofFrameHom f : α → β) '' S) :=
  FrameHomClass.map_sSup f S

/-- Galois connection between a frame hom and its right adjoint. -/
theorem galoisConnection (f : FrameHom α β) :
    GaloisConnection (f : α → β) f.rightAdjoint :=
  SigmaFrameHom.galoisConnection_of_sSup_preserving
    (SigmaFrameHom.ofFrameHom f) (map_sSup_image f)

theorem le_rightAdjoint (f : FrameHom α β) {x : α} {y : β} (hxy : f x ≤ y) :
    x ≤ f.rightAdjoint y :=
  (f.galoisConnection x y).1 hxy

theorem map_rightAdjoint_le (f : FrameHom α β) (y : β) :
    f (f.rightAdjoint y) ≤ y :=
  f.galoisConnection.l_u_le y

theorem le_rightAdjoint_map (f : FrameHom α β) (x : α) :
    x ≤ f.rightAdjoint (f x) :=
  f.galoisConnection.le_u_l x

theorem rightAdjoint_mono (f : FrameHom α β) : Monotone f.rightAdjoint :=
  f.galoisConnection.monotone_u

@[simp] theorem rightAdjoint_top (f : FrameHom α β) : f.rightAdjoint ⊤ = ⊤ :=
  SigmaFrameHom.rightAdjoint_top (SigmaFrameHom.ofFrameHom f)

theorem rightAdjoint_inf (f : FrameHom α β) (y₁ y₂ : β) :
    f.rightAdjoint (y₁ ⊓ y₂) = f.rightAdjoint y₁ ⊓ f.rightAdjoint y₂ :=
  f.galoisConnection.u_inf

theorem rightAdjoint_sInf (f : FrameHom α β) (S : Set β) :
    f.rightAdjoint (sInf S) = ⨅ y ∈ S, f.rightAdjoint y :=
  f.galoisConnection.u_sInf

theorem rightAdjoint_iInf (f : FrameHom α β) {ι : Sort*} (g : ι → β) :
    f.rightAdjoint (⨅ i, g i) = ⨅ i, f.rightAdjoint (g i) :=
  f.galoisConnection.u_iInf

end FrameHom
