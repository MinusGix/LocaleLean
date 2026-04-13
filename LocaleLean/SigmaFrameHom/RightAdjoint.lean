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

end SigmaFrameHom
