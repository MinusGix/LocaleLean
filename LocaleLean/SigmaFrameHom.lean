/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LocaleLean.SigmaFrame
import Mathlib.Order.Hom.CompleteLattice

/-!
# Sigma-frame homomorphisms

A *σ-frame homomorphism* is a map between σ-frames that preserves finite meets (⊓, ⊤)
and countable joins (ωSup of ascending chains).

In Simpson's terminology, these are the *σ-continuous maps* between σ-locales
(Definition 3.2): a σ-continuous map `f : X → Y` between σ-locales is given by a function
`f⁻¹ : O(Y) → O(X)` that preserves finite meets and countable joins.

## Main definitions

* `SigmaFrameHomClass` — typeclass for σ-frame morphism types
* `SigmaFrameHom` — bundled σ-frame homomorphism (notation `→σ`)
-/

open OmegaCompletePartialOrder (Chain)

universe u v w

/-! ### Chain utilities -/

/-- Apply a monotone function to a chain, producing a new chain. -/
def chainMap {α : Type u} {β : Type v} [Preorder α] [Preorder β]
    (c : Chain α) (f : α → β) (hf : Monotone f) : Chain β :=
  ⟨fun i => f (c i), fun _ _ h => hf (c.monotone h)⟩

@[simp]
theorem chainMap_apply {α : Type u} {β : Type v} [Preorder α] [Preorder β]
    (c : Chain α) (f : α → β) (hf : Monotone f) (i : ℕ) :
    (chainMap c f hf) i = f (c i) := rfl

/-! ### Monotonicity from inf-preservation -/

/-- A function preserving `⊓` between `SemilatticeInf` types is monotone. -/
theorem monotone_of_map_inf {α : Type u} {β : Type v} [SemilatticeInf α] [SemilatticeInf β]
    (f : α → β) (hf : ∀ a b : α, f (a ⊓ b) = f a ⊓ f b) : Monotone f := by
  intro a b hab
  calc f a = f (a ⊓ b) := by rw [inf_eq_left.mpr hab]
    _ = f a ⊓ f b := hf a b
    _ ≤ f b := inf_le_right

/-! ### Typeclass -/

/-- `SigmaFrameHomClass F α β` states that `F` is a type of σ-frame morphisms.
They preserve `⊓`, `⊤`, and `ωSup`. -/
class SigmaFrameHomClass (F : Type*) (α : Type u) (β : Type v) [SigmaFrame α] [SigmaFrame β]
    [FunLike F α β] : Prop extends InfTopHomClass F α β where
  /-- σ-frame morphisms preserve ωSup of ascending chains. -/
  map_ωSup (f : F) (c : Chain α) :
    f (OmegaCompletePartialOrder.ωSup c) =
    OmegaCompletePartialOrder.ωSup
      (chainMap c f (monotone_of_map_inf f (fun a b => map_inf f a b)))

namespace SigmaFrameHomClass

variable {F : Type*} {α : Type u} {β : Type v} [SigmaFrame α] [SigmaFrame β]
  [FunLike F α β] [SigmaFrameHomClass F α β]

theorem monotone (f : F) : Monotone f :=
  monotone_of_map_inf f (fun a b => InfHomClass.map_inf f a b)

end SigmaFrameHomClass

/-! ### Bundled type -/

/-- A σ-frame homomorphism is a map between σ-frames preserving ⊓, ⊤, and ωSup. -/
structure SigmaFrameHom (α : Type u) (β : Type v)
    [SigmaFrame α] [SigmaFrame β] extends InfTopHom α β where
  /-- A σ-frame homomorphism preserves ωSup of ascending chains. -/
  map_ωSup' (c : Chain α) :
    toFun (OmegaCompletePartialOrder.ωSup c) =
    OmegaCompletePartialOrder.ωSup
      (chainMap c toFun (monotone_of_map_inf toFun toInfTopHom.toInfHom.map_inf'))

infixr:25 " →σ " => SigmaFrameHom

namespace SigmaFrameHom

variable {α : Type u} {β : Type v} {γ : Type w}
variable [SigmaFrame α] [SigmaFrame β] [SigmaFrame γ]

instance : FunLike (α →σ β) α β where
  coe f := f.toFun
  coe_injective' f g h := by
    obtain ⟨⟨⟨_, _⟩, _⟩, _⟩ := f
    obtain ⟨⟨⟨_, _⟩, _⟩, _⟩ := g
    congr

instance : SigmaFrameHomClass (α →σ β) α β where
  map_inf f := f.toInfTopHom.toInfHom.map_inf'
  map_top f := f.toInfTopHom.map_top'
  map_ωSup f c := by
    have := f.map_ωSup' c
    convert this using 2

@[ext]
theorem ext {f g : α →σ β} (h : ∀ a, f a = g a) : f = g :=
  DFunLike.ext f g h

@[simp] theorem map_inf (f : α →σ β) (a b : α) : f (a ⊓ b) = f a ⊓ f b :=
  InfHomClass.map_inf f a b

@[simp] theorem map_top (f : α →σ β) : f ⊤ = ⊤ :=
  InfTopHomClass.map_top f

theorem monotone (f : α →σ β) : Monotone f :=
  SigmaFrameHomClass.monotone f

theorem map_ωSup (f : α →σ β) (c : Chain α) :
    f (OmegaCompletePartialOrder.ωSup c) =
    OmegaCompletePartialOrder.ωSup (chainMap c f f.monotone) := by
  have := @SigmaFrameHomClass.map_ωSup (α →σ β) α β _ _ _ _ f c
  convert this using 2

/-- The identity σ-frame homomorphism. -/
protected def id : α →σ α where
  toInfTopHom := InfTopHom.id α
  map_ωSup' c := by congr 1

@[simp] theorem id_apply (a : α) : (SigmaFrameHom.id : α →σ α) a = a := rfl

/-- Composition of σ-frame homomorphisms. -/
def comp (g : β →σ γ) (f : α →σ β) : α →σ γ where
  toInfTopHom := g.toInfTopHom.comp f.toInfTopHom
  map_ωSup' c := by
    change g (f (OmegaCompletePartialOrder.ωSup c)) = _
    rw [f.map_ωSup, g.map_ωSup]; congr 1

@[simp]
theorem comp_apply (g : β →σ γ) (f : α →σ β) (a : α) : (g.comp f) a = g (f a) := rfl

theorem comp_assoc {δ : Type*} [SigmaFrame δ] (h : γ →σ δ) (g : β →σ γ) (f : α →σ β) :
    (h.comp g).comp f = h.comp (g.comp f) := by ext; rfl

theorem id_comp (f : α →σ β) : SigmaFrameHom.id.comp f = f := by ext; rfl
theorem comp_id (f : α →σ β) : f.comp SigmaFrameHom.id = f := by ext; rfl

end SigmaFrameHom

/-! ### FrameHomClass → SigmaFrameHomClass -/

/-- Every `FrameHomClass` morphism between frames is a `SigmaFrameHomClass` morphism. -/
instance (priority := 100) FrameHomClass.toSigmaFrameHomClass
    {F : Type*} {α : Type u} {β : Type v}
    [Order.Frame α] [Order.Frame β] [FunLike F α β] [FrameHomClass F α β] :
    SigmaFrameHomClass F α β where
  map_ωSup f c := by
    change f (⨆ i, c i) = ⨆ i, (chainMap c f _ i)
    rw [map_iSup]; simp [chainMap_apply]

/-- Coerce a `FrameHom` to a `SigmaFrameHom`. -/
def SigmaFrameHom.ofFrameHom {α : Type u} {β : Type v} [Order.Frame α] [Order.Frame β]
    (f : FrameHom α β) : α →σ β where
  toInfTopHom := f.toInfTopHom
  map_ωSup' c := SigmaFrameHomClass.map_ωSup f c

/-! ## Future work

- `map_bot`: A σ-frame hom does NOT necessarily preserve ⊥ (unlike `FrameHom` which
  derives `map_bot` from `map_sSup` on the empty set). Could add as an extra axiom
  for a `BotSigmaFrameHom` or prove it in specific cases.
- `map_le_map`: `a ≤ b → f a ≤ f b` as a `@[simp]` lemma (just `f.monotone hab`).
- `SigmaFrameHom.toOrderHom`: coerce to `OrderHom` (monotone function).
- Isomorphisms: `SigmaFrameIso` or use Mathlib's `OrderIso` pattern.
-/
