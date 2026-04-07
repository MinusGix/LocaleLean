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

* `SigmaFrameHom` — bundled σ-frame homomorphism
-/

open OmegaCompletePartialOrder (Chain)

universe u v w

/-- Apply a monotone function to a chain, producing a new chain. -/
def chainMap {α : Type u} {β : Type v} [Preorder α] [Preorder β]
    (c : Chain α) (f : α → β) (hf : Monotone f) : Chain β :=
  ⟨fun i => f (c i), fun _ _ h => hf (c.monotone h)⟩

@[simp]
theorem chainMap_apply {α : Type u} {β : Type v} [Preorder α] [Preorder β]
    (c : Chain α) (f : α → β) (hf : Monotone f) (i : ℕ) :
    (chainMap c f hf) i = f (c i) := rfl

/-- A σ-frame homomorphism is a map between σ-frames preserving ⊓, ⊤, and ωSup. -/
structure SigmaFrameHom (α : Type u) (β : Type v)
    [SigmaFrame α] [SigmaFrame β] where
  toFun : α → β
  monotone' : Monotone toFun
  map_inf' (a b : α) : toFun (a ⊓ b) = toFun a ⊓ toFun b
  map_top' : toFun ⊤ = ⊤
  map_ωSup' (c : Chain α) :
    toFun (OmegaCompletePartialOrder.ωSup c) =
    OmegaCompletePartialOrder.ωSup (chainMap c toFun monotone')

infixr:25 " →σ " => SigmaFrameHom

namespace SigmaFrameHom

variable {α : Type u} {β : Type v} {γ : Type w}
variable [SigmaFrame α] [SigmaFrame β] [SigmaFrame γ]

instance : FunLike (α →σ β) α β where
  coe f := f.toFun
  coe_injective' f g h := by cases f; cases g; congr

@[ext]
theorem ext {f g : α →σ β} (h : ∀ a, f a = g a) : f = g :=
  DFunLike.ext f g h

@[simp] theorem map_inf (f : α →σ β) (a b : α) : f (a ⊓ b) = f a ⊓ f b := f.map_inf' a b
@[simp] theorem map_top (f : α →σ β) : f ⊤ = ⊤ := f.map_top'

theorem monotone (f : α →σ β) : Monotone f := f.monotone'

theorem map_ωSup (f : α →σ β) (c : Chain α) :
    f (OmegaCompletePartialOrder.ωSup c) =
    OmegaCompletePartialOrder.ωSup (chainMap c f f.monotone) := by
  have := f.map_ωSup' c
  -- The two chains differ only in the monotonicity proof, so they're equal
  convert this using 2

/-- The identity σ-frame homomorphism. -/
protected def id : α →σ α where
  toFun := _root_.id
  monotone' := monotone_id
  map_inf' _ _ := rfl
  map_top' := rfl
  map_ωSup' c := by congr 1

@[simp] theorem id_apply (a : α) : (SigmaFrameHom.id : α →σ α) a = a := rfl

/-- Composition of σ-frame homomorphisms. -/
def comp (g : β →σ γ) (f : α →σ β) : α →σ γ where
  toFun := g ∘ f
  monotone' := g.monotone.comp f.monotone
  map_inf' a b := by change g (f (a ⊓ b)) = _; simp
  map_top' := by change g (f ⊤) = ⊤; simp
  map_ωSup' c := by
    change g (f (OmegaCompletePartialOrder.ωSup c)) = _
    rw [f.map_ωSup, g.map_ωSup]; congr 1

@[simp]
theorem comp_apply (g : β →σ γ) (f : α →σ β) (a : α) : (g.comp f) a = g (f a) := rfl

theorem comp_assoc {δ : Type*} [SigmaFrame δ] (h : γ →σ δ) (g : β →σ γ) (f : α →σ β) :
    (h.comp g).comp f = h.comp (g.comp f) := by ext; rfl

theorem id_comp (f : α →σ β) : SigmaFrameHom.id.comp f = f := by ext; rfl
theorem comp_id (f : α →σ β) : f.comp SigmaFrameHom.id = f := by ext; rfl

/-- Every `FrameHom` gives rise to a `SigmaFrameHom`. -/
def ofFrameHom {α : Type u} {β : Type v} [Order.Frame α] [Order.Frame β]
    (f : FrameHom α β) : α →σ β where
  toFun := f
  monotone' a b hab := by
    have key : f.toFun a = f.toFun a ⊓ f.toFun b := by
      conv_lhs => rw [show a = a ⊓ b from (inf_eq_left.mpr hab).symm]
      exact f.toInfTopHom.toInfHom.map_inf' a b
    calc f.toFun a = f.toFun a ⊓ f.toFun b := key
      _ ≤ f.toFun b := inf_le_right
  map_inf' := f.toInfTopHom.toInfHom.map_inf'
  map_top' := f.toInfTopHom.map_top'
  map_ωSup' c := by
    -- ωSup c = ⨆ i, c i for CompleteLattice instances
    change f (⨆ i, c i) = ⨆ i, (chainMap c f _ i)
    rw [map_iSup]
    simp [chainMap_apply]

end SigmaFrameHom
