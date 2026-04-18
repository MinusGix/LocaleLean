/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LocaleLean.SigmaFrame
import Mathlib.Order.Hom.CompleteLattice

/-!
# Sigma-frame homomorphisms

A *σ-frame homomorphism* is a map between σ-frames that preserves finite meets (⊓, ⊤),
the bottom element (⊥), and countable joins (σSup).

In Simpson's terminology, these are the *σ-continuous maps* between σ-locales
(Definition 3.2): a σ-continuous map `f : X → Y` between σ-locales is given by a function
`f⁻¹ : O(Y) → O(X)` that preserves finite meets and countable joins (including the
empty join, which is ⊥).

## Main definitions

* `SigmaFrameHomClass` — typeclass for σ-frame morphism types
* `SigmaFrameHom` — bundled σ-frame homomorphism (notation `→σ`)
-/

universe u v w

/-- `SigmaFrameHomClass F α β` states that `F` is a type of σ-frame morphisms.
They preserve `⊓`, `⊤`, `⊥`, and `σSup`. -/
class SigmaFrameHomClass (F : Type*) (α : Type u) (β : Type v) [SigmaFrame α] [SigmaFrame β]
    [FunLike F α β] : Prop extends InfTopHomClass F α β where
  /-- σ-frame morphisms preserve ⊥ (the empty countable join). -/
  map_bot (f : F) : f ⊥ = ⊥
  /-- σ-frame morphisms preserve σSup. -/
  map_σSup (f : F) (s : ℕ → α) :
    f (SigmaCompleteLattice.σSup s) = SigmaCompleteLattice.σSup (fun i => f (s i))

namespace SigmaFrameHomClass

variable {F : Type*} {α : Type u} {β : Type v} [SigmaFrame α] [SigmaFrame β]
  [FunLike F α β] [SigmaFrameHomClass F α β]

theorem monotone (f : F) : Monotone f := by
  intro a b hab
  have h : f (a ⊓ b) = f a ⊓ f b := map_inf f a b
  calc f a = f (a ⊓ b) := by rw [inf_eq_left.mpr hab]
    _ = f a ⊓ f b := h
    _ ≤ f b := inf_le_right

end SigmaFrameHomClass

/-- A σ-frame homomorphism is a map between σ-frames preserving ⊓, ⊤, ⊥, and σSup. -/
structure SigmaFrameHom (α : Type u) (β : Type v)
    [SigmaFrame α] [SigmaFrame β] extends InfTopHom α β where
  /-- Preserves ⊥. -/
  map_bot' : toFun ⊥ = ⊥
  /-- Preserves σSup. -/
  map_σSup' (s : ℕ → α) :
    toFun (SigmaCompleteLattice.σSup s) = SigmaCompleteLattice.σSup (fun i => toFun (s i))

infixr:25 " →σ " => SigmaFrameHom

namespace SigmaFrameHom

variable {α : Type u} {β : Type v} {γ : Type w}
variable [SigmaFrame α] [SigmaFrame β] [SigmaFrame γ]

instance : FunLike (α →σ β) α β where
  coe f := f.toFun
  coe_injective' f g h := by
    obtain ⟨⟨⟨_, _⟩, _⟩, _, _⟩ := f
    obtain ⟨⟨⟨_, _⟩, _⟩, _, _⟩ := g
    congr

instance : SigmaFrameHomClass (α →σ β) α β where
  map_inf f := f.toInfTopHom.toInfHom.map_inf'
  map_top f := f.toInfTopHom.map_top'
  map_bot f := f.map_bot'
  map_σSup f := f.map_σSup'

@[ext]
theorem ext {f g : α →σ β} (h : ∀ a, f a = g a) : f = g :=
  DFunLike.ext f g h

@[simp] theorem map_inf (f : α →σ β) (a b : α) : f (a ⊓ b) = f a ⊓ f b :=
  InfHomClass.map_inf f a b

@[simp] theorem map_top (f : α →σ β) : f ⊤ = ⊤ :=
  InfTopHomClass.map_top f

@[simp] theorem map_bot (f : α →σ β) : f ⊥ = ⊥ :=
  f.map_bot'

@[simp] theorem map_σSup (f : α →σ β) (s : ℕ → α) :
    f (SigmaCompleteLattice.σSup s) = SigmaCompleteLattice.σSup (fun i => f (s i)) :=
  f.map_σSup' s

theorem monotone (f : α →σ β) : Monotone f :=
  SigmaFrameHomClass.monotone f

/-- σ-frame homs preserve binary joins (derived from σSup). -/
theorem map_sup (f : α →σ β) (a b : α) : f (a ⊔ b) = f a ⊔ f b := by
  rw [SigmaCompleteLattice.sup_eq_σSup a b, map_σSup,
      SigmaCompleteLattice.sup_eq_σSup (f a) (f b)]
  congr 1; ext i; match i with | 0 => rfl | _ + 1 => rfl

/-- σ-frame homs preserve `σiSup` (countable join indexed by an `Encodable` type). -/
theorem map_σiSup {ι : Type*} [Encodable ι] (f : α →σ β) (g : ι → α) :
    f (SigmaCompleteLattice.σiSup g) =
      SigmaCompleteLattice.σiSup (fun i => f (g i)) := by
  unfold SigmaCompleteLattice.σiSup
  rw [map_σSup]
  congr 1; ext n
  rcases Encodable.decode (α := ι) n with _ | i
  · exact map_bot f
  · rfl

/-- σ-frame homs commute with the common "conditional σiSup" form: pushing `f`
through `σiSup (fun i => if P i then g i else ⊥)` yields
`σiSup (fun i => if P i then f (g i) else ⊥)`. -/
theorem map_σiSup_if {ι : Type*} [Encodable ι] (f : α →σ β)
    (P : ι → Prop) [DecidablePred P] (g : ι → α) :
    f (SigmaCompleteLattice.σiSup (fun i => if P i then g i else (⊥ : α))) =
      SigmaCompleteLattice.σiSup (fun i => if P i then f (g i) else (⊥ : β)) := by
  rw [map_σiSup]
  congr 1
  funext i
  by_cases hP : P i
  · rw [if_pos hP, if_pos hP]
  · rw [if_neg hP, if_neg hP, map_bot f]

/-- The identity σ-frame homomorphism. -/
protected def id : α →σ α where
  toInfTopHom := InfTopHom.id α
  map_bot' := rfl
  map_σSup' _ := rfl

@[simp] theorem id_apply (a : α) : (SigmaFrameHom.id : α →σ α) a = a := rfl

/-- Composition of σ-frame homomorphisms. -/
def comp (g : β →σ γ) (f : α →σ β) : α →σ γ where
  toInfTopHom := g.toInfTopHom.comp f.toInfTopHom
  map_bot' := by
    change g.toFun (f.toFun ⊥) = ⊥
    rw [f.map_bot', g.map_bot']
  map_σSup' s := by
    change g.toFun (f.toFun (SigmaCompleteLattice.σSup s)) =
           SigmaCompleteLattice.σSup (fun i => g.toFun (f.toFun (s i)))
    rw [f.map_σSup' s, g.map_σSup']

@[simp]
theorem comp_apply (g : β →σ γ) (f : α →σ β) (a : α) : (g.comp f) a = g (f a) := rfl

theorem comp_assoc {δ : Type*} [SigmaFrame δ] (h : γ →σ δ) (g : β →σ γ) (f : α →σ β) :
    (h.comp g).comp f = h.comp (g.comp f) := by ext; rfl

theorem id_comp (f : α →σ β) : SigmaFrameHom.id.comp f = f := by ext; rfl
theorem comp_id (f : α →σ β) : f.comp SigmaFrameHom.id = f := by ext; rfl

/-! ### Pointwise order

For any σ-frame homs `f g : α →σ β`, the pointwise order `f ≤ g ↔ ∀ a, f a ≤ g a`
makes `α →σ β` a partial order. Inherited from the pointwise order on `α → β`
via `DFunLike.coe`, which is injective. -/

instance : PartialOrder (α →σ β) :=
  PartialOrder.lift _ DFunLike.coe_injective

theorem le_def {f g : α →σ β} : f ≤ g ↔ ∀ a, f a ≤ g a := Iff.rfl

@[simp] theorem coe_le_coe {f g : α →σ β} :
    (f : α → β) ≤ (g : α → β) ↔ f ≤ g := Iff.rfl

/-- Composition is monotone in the inner argument: if `g₁ ≤ g₂` then
`f.comp g₁ ≤ f.comp g₂` for any `f` (using monotonicity of `f`). -/
theorem comp_le_comp_left (f : β →σ γ) {g₁ g₂ : α →σ β} (h : g₁ ≤ g₂) :
    f.comp g₁ ≤ f.comp g₂ :=
  fun a => SigmaFrameHomClass.monotone f (h a)

/-- Composition is monotone in the outer argument: if `f₁ ≤ f₂` then
`f₁.comp g ≤ f₂.comp g` for any `g`. -/
theorem comp_le_comp_right {f₁ f₂ : β →σ γ} (h : f₁ ≤ f₂) (g : α →σ β) :
    f₁.comp g ≤ f₂.comp g :=
  fun a => h (g a)

end SigmaFrameHom

/-! ### FrameHomClass → SigmaFrameHomClass -/

/-- Every `FrameHomClass` morphism between frames is a `SigmaFrameHomClass` morphism. -/
instance (priority := 100) FrameHomClass.toSigmaFrameHomClass
    {F : Type*} {α : Type u} {β : Type v}
    [Order.Frame α] [Order.Frame β] [FunLike F α β] [FrameHomClass F α β] :
    SigmaFrameHomClass F α β where
  map_bot f := by
    have h1 : f (sSup ∅) = sSup (f '' ∅) := FrameHomClass.map_sSup f ∅
    rwa [sSup_empty, Set.image_empty, sSup_empty] at h1
  map_σSup f s := by
    change f (⨆ i, s i) = ⨆ i, f (s i)
    rw [map_iSup]

/-- Coerce a `FrameHom` to a `SigmaFrameHom`. -/
def SigmaFrameHom.ofFrameHom {α : Type u} {β : Type v} [Order.Frame α] [Order.Frame β]
    (f : FrameHom α β) : α →σ β where
  toInfTopHom := f.toInfTopHom
  map_bot' := by
    have h1 : f (sSup ∅) = sSup (f '' ∅) := FrameHomClass.map_sSup f ∅
    rwa [sSup_empty, Set.image_empty, sSup_empty] at h1
  map_σSup' s := SigmaFrameHomClass.map_σSup f s

/-! ## Future work

- `SigmaFrameHom.toOrderHom`: coerce to `OrderHom`.
- Isomorphisms: `SigmaFrameIso` or use Mathlib's `OrderIso`.
-/
