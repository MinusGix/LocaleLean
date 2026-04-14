/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LocaleLean.SigmaFrame
import LocaleLean.SigmaFrameHom

/-!
# Manuell §1.2 — Regular and completely regular σ-frames

We formalize Manuell's "rather below" relation `≺` and "completely below"
relation `≺≺`, plus regularity and complete regularity for σ-frames.

* `RatherBelow a b := ∃ z, a ⊓ z = ⊥ ∧ b ⊔ z = ⊤`. Notation `a ≺σ b`.
* `CompletelyBelow a b`: largest interpolating relation `R` with `R ⊆ ≺σ` and
  `R a b`. Captured via existence of an interpolating ℚ∩[0,1]-indexed family.
* `IsRegular α`: every element is a countable join of rather-below elements.
* `IsCompletelyRegular α`: every element is a countable join of
  completely-below elements.
* `IsZeroDimensional α`: every element is a countable join of complemented
  elements.

`Order.Frame` versions / arbitrary-cardinality versions are out of scope here;
this file targets the κ = ω₁ case.

## References

* Manuell, *Congruence frames of frames and κ-frames*, §1.2.
-/

universe u

variable {α : Type u}

/-! ### Rather-below relation -/

/-- `a ≺σ b` (rather below): there is a separating element `z` with
`a ⊓ z = ⊥` and `b ⊔ z = ⊤`. -/
def RatherBelow [Lattice α] [BoundedOrder α] (a b : α) : Prop :=
  ∃ z : α, a ⊓ z = ⊥ ∧ b ⊔ z = ⊤

@[inherit_doc] scoped[SigmaFrame] infix:50 " ≺σ " => RatherBelow

namespace RatherBelow

variable [Lattice α] [BoundedOrder α]

theorem le_of_le_left {a b c : α} (hab : a ≤ b) (hbc : RatherBelow b c) :
    RatherBelow a c := by
  obtain ⟨z, h1, h2⟩ := hbc
  exact ⟨z, le_bot_iff.mp (le_trans (inf_le_inf_right z hab) h1.le), h2⟩

theorem le_of_le_right {a b c : α} (hab : RatherBelow a b) (hbc : b ≤ c) :
    RatherBelow a c := by
  obtain ⟨z, h1, h2⟩ := hab
  exact ⟨z, h1, top_unique <| h2.ge.trans (sup_le_sup_right hbc z)⟩

end RatherBelow

/-- Rather-below implies `≤` in any distributive lattice. -/
theorem RatherBelow.le_of_distrib [DistribLattice α] [BoundedOrder α]
    {a b : α} (h : RatherBelow a b) : a ≤ b := by
  obtain ⟨z, hinf, hsup⟩ := h
  -- a = a ⊓ ⊤ = a ⊓ (b ⊔ z) = (a ⊓ b) ⊔ (a ⊓ z) = (a ⊓ b) ⊔ ⊥ = a ⊓ b ≤ b.
  calc a = a ⊓ ⊤ := (inf_top_eq a).symm
    _ = a ⊓ (b ⊔ z) := by rw [hsup]
    _ = (a ⊓ b) ⊔ (a ⊓ z) := inf_sup_left a b z
    _ = (a ⊓ b) ⊔ ⊥ := by rw [hinf]
    _ = a ⊓ b := sup_bot_eq _
    _ ≤ b := inf_le_right

namespace RatherBelow

variable [Lattice α] [BoundedOrder α]

@[refl] theorem bot_self : RatherBelow (⊥ : α) ⊥ :=
  ⟨⊤, by simp, by simp⟩

theorem bot {a : α} : RatherBelow ⊥ a := ⟨⊤, by simp, by simp⟩

theorem self_top {a : α} : RatherBelow a ⊤ := ⟨⊥, by simp, by simp⟩

end RatherBelow

/-! ### Regular σ-frames -/

/-- A σ-frame is *regular* if every element is a countable join of elements
rather below it. -/
class IsRegularσFrame (α : Type u) [SigmaFrame α] : Prop where
  exists_rather_below : ∀ a : α,
    ∃ f : ℕ → α, (∀ n, RatherBelow (f n) a) ∧ a = SigmaCompleteLattice.σSup f

/-! ### Complemented elements and zero-dimensionality -/

/-- An element `a` is *complemented* if there is `b` with `a ⊓ b = ⊥` and
`a ⊔ b = ⊤`. -/
def IsComplementedElem [Lattice α] [BoundedOrder α] (a : α) : Prop :=
  ∃ b, a ⊓ b = ⊥ ∧ a ⊔ b = ⊤

theorem IsComplementedElem.ratherBelow_self [Lattice α] [BoundedOrder α]
    {a : α} (h : IsComplementedElem a) : RatherBelow a a :=
  h

/-- A σ-frame is *zero-dimensional* if every element is a countable join of
complemented elements. -/
class IsZeroDimensionalσFrame (α : Type u) [SigmaFrame α] : Prop where
  exists_complemented : ∀ a : α,
    ∃ f : ℕ → α, (∀ n, IsComplementedElem (f n) ∧ f n ≤ a) ∧
      a = SigmaCompleteLattice.σSup f

/-- Zero-dimensional implies regular: complemented elements are rather below
themselves, hence rather below any element they're ≤. -/
instance (priority := 100) IsZeroDimensionalσFrame.toIsRegularσFrame
    {α : Type u} [SigmaFrame α] [h : IsZeroDimensionalσFrame α] :
    IsRegularσFrame α where
  exists_rather_below a := by
    obtain ⟨f, hf, hsup⟩ := h.exists_complemented a
    refine ⟨f, fun n => ?_, hsup⟩
    exact RatherBelow.le_of_le_right (hf n).1.ratherBelow_self (hf n).2

/-! ### Dense and codense σ-frame homomorphisms -/

/-- A σ-frame hom is *dense* if it sends only `⊥` to `⊥`. -/
def SigmaFrameHom.IsDense {α β : Type*} [SigmaFrame α] [SigmaFrame β]
    (f : α →σ β) : Prop :=
  ∀ a : α, f a = ⊥ → a = ⊥

/-- A σ-frame hom is *codense* if it sends only `⊤` to `⊤`. -/
def SigmaFrameHom.IsCodense {α β : Type*} [SigmaFrame α] [SigmaFrame β]
    (f : α →σ β) : Prop :=
  ∀ a : α, f a = ⊤ → a = ⊤

/-- **Manuell §1.2.** A codense σ-frame hom out of a regular σ-frame is
injective.

Proof: for `x ≺σ a`, there is `z` with `x ⊓ z = ⊥` and `a ⊔ z = ⊤`. From
`f a = f b` we get `f (b ⊔ z) = f (a ⊔ z) = ⊤`, so codensity gives `b ⊔ z = ⊤`.
Then `x = x ⊓ ⊤ = x ⊓ (b ⊔ z) = (x ⊓ b) ⊔ (x ⊓ z) = x ⊓ b`, so `x ≤ b`.
Regularity of the domain expresses `a` as a countable join of such `x`s. -/
theorem SigmaFrameHom.IsCodense.injective_of_regular_domain
    {α β : Type*} [SigmaFrame α] [IsRegularσFrame α] [SigmaFrame β]
    (f : α →σ β) (h : f.IsCodense) : Function.Injective f := by
  suffices hle : ∀ a b : α, f a = f b → a ≤ b by
    intro a b hab
    exact le_antisymm (hle a b hab) (hle b a hab.symm)
  intro a b hfab
  -- Express `a` as `σSup` of rather-below witnesses and show each is ≤ b.
  obtain ⟨ι, hι, hsup⟩ := IsRegularσFrame.exists_rather_below (α := α) a
  rw [hsup]
  refine SigmaCompleteLattice.σSup_le _ _ (fun n => ?_)
  obtain ⟨z, hxz, haz⟩ := hι n
  -- `a ⊔ z = ⊤` pushes through to `b ⊔ z = ⊤` via codensity and `f a = f b`.
  have hfaz : f a ⊔ f z = ⊤ := by rw [← f.map_sup, haz, map_top]
  have hfbz : f (b ⊔ z) = ⊤ := by rw [f.map_sup, ← hfab, hfaz]
  have hbz : b ⊔ z = ⊤ := h _ hfbz
  -- `ι n ⊓ z = ⊥` + `b ⊔ z = ⊤` + distributivity → `ι n ≤ b`.
  calc ι n = ι n ⊓ ⊤ := (inf_top_eq _).symm
    _ = ι n ⊓ (b ⊔ z) := by rw [hbz]
    _ = (ι n ⊓ b) ⊔ (ι n ⊓ z) := inf_sup_left _ _ _
    _ = (ι n ⊓ b) ⊔ ⊥ := by rw [hxz]
    _ = ι n ⊓ b := sup_bot_eq _
    _ ≤ b := inf_le_right

/-! ### Completely-below relation

Manuell's `≺≺` is the largest interpolating sub-relation of `≺σ`. We encode
this existentially: `a ≺≺ b` iff there exists some relation `R` with `R a b`
such that `R ⊆ ≺σ` and `R` interpolates (every `R`-step factors into two).
This is equivalent to Manuell's ℚ-indexed definition without needing countable
choice at the definitional level — any ℚ-indexed interpolating family gives
such an `R`, and conversely `R`'s interpolation property produces a ℚ-indexed
family under DC. -/

/-- `a ≺≺σ b` (completely below): there exists an interpolating sub-relation of
`≺σ` relating `a` to `b`. -/
def CompletelyBelow [Lattice α] [BoundedOrder α] (a b : α) : Prop :=
  ∃ R : α → α → Prop, R a b ∧ (∀ x y, R x y → RatherBelow x y) ∧
    (∀ x y, R x y → ∃ z, R x z ∧ R z y)

@[inherit_doc] scoped[SigmaFrame] infix:50 " ≺≺σ " => CompletelyBelow

namespace CompletelyBelow

variable [Lattice α] [BoundedOrder α]

theorem ratherBelow {a b : α} (h : CompletelyBelow a b) : RatherBelow a b := by
  obtain ⟨R, hab, hsub, _⟩ := h
  exact hsub a b hab

/-- Interpolation: `a ≺≺σ b` factors through some `z` on both sides. -/
theorem interpolates {a b : α} (h : CompletelyBelow a b) :
    ∃ z, CompletelyBelow a z ∧ CompletelyBelow z b := by
  obtain ⟨R, hab, hsub, hint⟩ := h
  obtain ⟨z, haz, hzb⟩ := hint a b hab
  exact ⟨z, ⟨R, haz, hsub, hint⟩, ⟨R, hzb, hsub, hint⟩⟩

/-- `≺≺σ` is weakened on the left by `≤`. -/
theorem le_of_le_left {a b c : α} (hab : a ≤ b) (hbc : CompletelyBelow b c) :
    CompletelyBelow a c := by
  obtain ⟨R, hbc', hsub, hint⟩ := hbc
  refine ⟨fun u v => R u v ∨ (u ≤ b ∧ R b v), Or.inr ⟨hab, hbc'⟩, ?_, ?_⟩
  · rintro x y (hR | ⟨hxb, hR⟩)
    · exact hsub x y hR
    · exact RatherBelow.le_of_le_left hxb (hsub b y hR)
  · rintro x y (hR | ⟨hxb, hR⟩)
    · obtain ⟨z, h1, h2⟩ := hint x y hR
      exact ⟨z, Or.inl h1, Or.inl h2⟩
    · obtain ⟨z, h1, h2⟩ := hint b y hR
      exact ⟨z, Or.inr ⟨hxb, h1⟩, Or.inl h2⟩

/-- `≺≺σ` is weakened on the right by `≤`. -/
theorem le_of_le_right {a b c : α} (hab : CompletelyBelow a b) (hbc : b ≤ c) :
    CompletelyBelow a c := by
  obtain ⟨R, hab', hsub, hint⟩ := hab
  refine ⟨fun u v => R u v ∨ (R u b ∧ v = c), Or.inr ⟨hab', rfl⟩, ?_, ?_⟩
  · rintro x y (hR | ⟨hR, rfl⟩)
    · exact hsub x y hR
    · exact RatherBelow.le_of_le_right (hsub x b hR) hbc
  · rintro x y (hR | ⟨hR, rfl⟩)
    · obtain ⟨z, h1, h2⟩ := hint x y hR
      exact ⟨z, Or.inl h1, Or.inl h2⟩
    · obtain ⟨z, h1, h2⟩ := hint x b hR
      exact ⟨z, Or.inl h1, Or.inr ⟨h2, rfl⟩⟩

/-- `⊥ ≺≺σ a` for any `a`. -/
theorem bot {a : α} : CompletelyBelow (⊥ : α) a :=
  ⟨fun u _ => u = ⊥, rfl,
    fun x _ hx => hx ▸ RatherBelow.bot,
    fun _ _ hx => ⟨⊥, hx, rfl⟩⟩

/-- `a ≺≺σ ⊤` for any `a`. -/
theorem self_top {a : α} : CompletelyBelow a (⊤ : α) :=
  ⟨fun _ v => v = ⊤, rfl,
    fun _ y hy => hy ▸ RatherBelow.self_top,
    fun _ _ hy => ⟨⊤, rfl, hy⟩⟩

end CompletelyBelow

/-- Rather-below implies `≤` in any distributive lattice (corollary). -/
theorem CompletelyBelow.le [DistribLattice α] [BoundedOrder α]
    {a b : α} (h : CompletelyBelow a b) : a ≤ b :=
  h.ratherBelow.le_of_distrib

/-- A σ-frame is *completely regular* if every element is a countable join of
completely-below elements. -/
class IsCompletelyRegularσFrame (α : Type u) [SigmaFrame α] : Prop where
  exists_completely_below : ∀ a : α,
    ∃ f : ℕ → α, (∀ n, CompletelyBelow (f n) a) ∧
      a = SigmaCompleteLattice.σSup f

instance (priority := 100) IsCompletelyRegularσFrame.toIsRegularσFrame
    {α : Type u} [SigmaFrame α] [h : IsCompletelyRegularσFrame α] :
    IsRegularσFrame α where
  exists_rather_below a := by
    obtain ⟨f, hf, hsup⟩ := h.exists_completely_below a
    exact ⟨f, fun n => (hf n).ratherBelow, hsup⟩
