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

namespace RatherBelow

variable [DistribLattice α] [BoundedOrder α]

/-- `≺σ` is compatible with binary meets. -/
theorem inf_congr {a b a' b' : α}
    (h : RatherBelow a b) (h' : RatherBelow a' b') :
    RatherBelow (a ⊓ a') (b ⊓ b') := by
  obtain ⟨z₁, hinf₁, hsup₁⟩ := h
  obtain ⟨z₂, hinf₂, hsup₂⟩ := h'
  refine ⟨z₁ ⊔ z₂, ?_, ?_⟩
  · -- (a ⊓ a') ⊓ (z₁ ⊔ z₂) = (a ⊓ a' ⊓ z₁) ⊔ (a ⊓ a' ⊓ z₂) ≤ (a ⊓ z₁) ⊔ (a' ⊓ z₂) = ⊥.
    rw [inf_sup_left]
    apply le_antisymm _ bot_le
    refine sup_le ?_ ?_
    · calc a ⊓ a' ⊓ z₁ ≤ a ⊓ z₁ := by
            rw [inf_right_comm]; exact inf_le_left
        _ = ⊥ := hinf₁
    · calc a ⊓ a' ⊓ z₂ ≤ a' ⊓ z₂ := by
            rw [inf_comm a, inf_right_comm]; exact inf_le_left
        _ = ⊥ := hinf₂
  · -- (b ⊓ b') ⊔ (z₁ ⊔ z₂) = (b ⊔ z₁ ⊔ z₂) ⊓ (b' ⊔ z₁ ⊔ z₂) ≥ ⊤ ⊓ ⊤ = ⊤.
    rw [sup_inf_right]
    apply top_unique
    refine le_inf ?_ ?_
    · rw [← sup_assoc, hsup₁, top_sup_eq]
    · rw [sup_comm z₁ z₂, ← sup_assoc, hsup₂, top_sup_eq]

/-- `≺σ` is compatible with binary joins. -/
theorem sup_congr {a b a' b' : α}
    (h : RatherBelow a b) (h' : RatherBelow a' b') :
    RatherBelow (a ⊔ a') (b ⊔ b') := by
  obtain ⟨z₁, hinf₁, hsup₁⟩ := h
  obtain ⟨z₂, hinf₂, hsup₂⟩ := h'
  refine ⟨z₁ ⊓ z₂, ?_, ?_⟩
  · -- (a ⊔ a') ⊓ (z₁ ⊓ z₂) = (a ⊓ z₁ ⊓ z₂) ⊔ (a' ⊓ z₁ ⊓ z₂) ≤ (a ⊓ z₁) ⊔ (a' ⊓ z₂) = ⊥.
    rw [inf_sup_right]
    apply le_antisymm _ bot_le
    refine sup_le ?_ ?_
    · calc a ⊓ (z₁ ⊓ z₂) ≤ a ⊓ z₁ := by
            rw [← inf_assoc]; exact inf_le_left
        _ = ⊥ := hinf₁
    · calc a' ⊓ (z₁ ⊓ z₂) ≤ a' ⊓ z₂ := by
            rw [inf_comm z₁, ← inf_assoc]; exact inf_le_left
        _ = ⊥ := hinf₂
  · -- (b ⊔ b') ⊔ (z₁ ⊓ z₂) = (b ⊔ b' ⊔ z₁) ⊓ (b ⊔ b' ⊔ z₂) ≥ ⊤ ⊓ ⊤ = ⊤.
    rw [sup_inf_left]
    apply top_unique
    refine le_inf ?_ ?_
    · rw [sup_assoc, sup_comm b' z₁, ← sup_assoc, hsup₁, top_sup_eq]
    · rw [sup_assoc, hsup₂, sup_top_eq]

end RatherBelow

namespace RatherBelow

/-- Pseudocomplement flip: `x ≺σ y → yᶜ ≺σ xᶜ`. Witness: take `y` itself,
using `yᶜ ⊓ y = ⊥` and the fact that the original separator `z` satisfies
`z ≤ xᶜ`, hence `xᶜ ⊔ y ≥ z ⊔ y = ⊤`. -/
theorem compl_flip [Order.Frame α] {x y : α} (h : RatherBelow x y) :
    RatherBelow (yᶜ) (xᶜ) := by
  obtain ⟨z, hinf, hsup⟩ := h
  refine ⟨y, compl_inf_self y, ?_⟩
  have hz : z ≤ xᶜ :=
    (disjoint_iff.mpr ((inf_comm z x).trans hinf)).le_compl_right
  apply top_unique
  calc (⊤ : α) = y ⊔ z := hsup.symm
    _ = z ⊔ y := sup_comm y z
    _ ≤ xᶜ ⊔ y := sup_le_sup_right hz y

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
    fun _ _ hx => hx ▸ RatherBelow.bot,
    fun _ _ hx => ⟨⊥, hx, rfl⟩⟩

/-- `a ≺≺σ ⊤` for any `a`. -/
theorem self_top {a : α} : CompletelyBelow a (⊤ : α) :=
  ⟨fun _ v => v = ⊤, rfl,
    fun _ _ hy => hy ▸ RatherBelow.self_top,
    fun _ _ hy => ⟨⊤, rfl, hy⟩⟩

end CompletelyBelow

/-- A frame is *completely regular* if every element is an arbitrary join of
completely-below elements. This is the frame-level analogue of
`IsCompletelyRegularσFrame` (which requires countable joins). In a
completely regular frame, `Coz L ⊊ L` in general — the interesting
sub-σ-frame of cozero elements. -/
class IsCompletelyRegularFrame (α : Type u) [Order.Frame α] : Prop where
  join_completely_below : ∀ a : α, a = sSup {x | CompletelyBelow x a}

namespace CompletelyBelow

variable [DistribLattice α] [BoundedOrder α]

/-- `CompletelyBelow` implies `≤` (corollary of `ratherBelow`). -/
theorem le {a b : α} (h : CompletelyBelow a b) : a ≤ b :=
  h.ratherBelow.le_of_distrib

/-- `≺≺σ` is transitive. -/
theorem trans {a b c : α}
    (hab : CompletelyBelow a b) (hbc : CompletelyBelow b c) :
    CompletelyBelow a c :=
  hab.le_of_le_right hbc.le

/-- `≺≺σ` is compatible with binary meets. -/
theorem inf_congr {a b a' b' : α}
    (h : CompletelyBelow a b) (h' : CompletelyBelow a' b') :
    CompletelyBelow (a ⊓ a') (b ⊓ b') := by
  obtain ⟨R₁, hab₁, hsub₁, hint₁⟩ := h
  obtain ⟨R₂, hab₂, hsub₂, hint₂⟩ := h'
  refine ⟨fun u v => ∃ x y x' y', R₁ x y ∧ R₂ x' y' ∧ u = x ⊓ x' ∧ v = y ⊓ y',
    ⟨a, b, a', b', hab₁, hab₂, rfl, rfl⟩, ?_, ?_⟩
  · rintro u v ⟨x, y, x', y', hR₁, hR₂, rfl, rfl⟩
    exact (hsub₁ x y hR₁).inf_congr (hsub₂ x' y' hR₂)
  · rintro u v ⟨x, y, x', y', hR₁, hR₂, rfl, rfl⟩
    obtain ⟨z, hxz, hzy⟩ := hint₁ x y hR₁
    obtain ⟨z', hxz', hzy'⟩ := hint₂ x' y' hR₂
    exact ⟨z ⊓ z', ⟨x, z, x', z', hxz, hxz', rfl, rfl⟩,
                    ⟨z, y, z', y', hzy, hzy', rfl, rfl⟩⟩

/-- `≺≺σ` is compatible with binary joins. -/
theorem sup_congr {a b a' b' : α}
    (h : CompletelyBelow a b) (h' : CompletelyBelow a' b') :
    CompletelyBelow (a ⊔ a') (b ⊔ b') := by
  obtain ⟨R₁, hab₁, hsub₁, hint₁⟩ := h
  obtain ⟨R₂, hab₂, hsub₂, hint₂⟩ := h'
  refine ⟨fun u v => ∃ x y x' y', R₁ x y ∧ R₂ x' y' ∧ u = x ⊔ x' ∧ v = y ⊔ y',
    ⟨a, b, a', b', hab₁, hab₂, rfl, rfl⟩, ?_, ?_⟩
  · rintro u v ⟨x, y, x', y', hR₁, hR₂, rfl, rfl⟩
    exact (hsub₁ x y hR₁).sup_congr (hsub₂ x' y' hR₂)
  · rintro u v ⟨x, y, x', y', hR₁, hR₂, rfl, rfl⟩
    obtain ⟨z, hxz, hzy⟩ := hint₁ x y hR₁
    obtain ⟨z', hxz', hzy'⟩ := hint₂ x' y' hR₂
    exact ⟨z ⊔ z', ⟨x, z, x', z', hxz, hxz', rfl, rfl⟩,
                    ⟨z, y, z', y', hzy, hzy', rfl, rfl⟩⟩

end CompletelyBelow

namespace CompletelyBelow

/-- Complete approximation of an element by itself is exactly
complementedness. The constant relation gives the reverse direction. -/
theorem self_iff [Lattice α] [BoundedOrder α] {a : α} :
    CompletelyBelow a a ↔ IsComplementedElem a := by
  refine ⟨fun h => h.ratherBelow, fun h => ?_⟩
  refine ⟨fun u v => u = a ∧ v = a, ⟨rfl, rfl⟩, ?_, ?_⟩
  · rintro _ _ ⟨rfl, rfl⟩
    exact h.ratherBelow_self
  rintro _ _ ⟨rfl, rfl⟩
  exact ⟨_, ⟨rfl, rfl⟩, rfl, rfl⟩

/-- Restriction to a complemented element preserves complete approximation.
The meet rule is Picado–Pultr V.5.7(6). -/
theorem inf_completelyBelow_of_completelyBelow [DistribLattice α] [BoundedOrder α]
    {a b c : α} (ha : IsComplementedElem a) (hb : CompletelyBelow b c) :
    CompletelyBelow (a ⊓ b) (a ⊓ c) :=
  (self_iff.mpr ha).inf_congr hb

theorem inf_completelyBelow_left [DistribLattice α] [BoundedOrder α]
    {a b c : α} (ha : IsComplementedElem a) (hb : CompletelyBelow b c) :
    CompletelyBelow (a ⊓ b) a :=
  (inf_completelyBelow_of_completelyBelow ha hb).le_of_le_right inf_le_left

/-- The extra hypothesis on the fixed factor is sharp. Merely assuming
it completely below the common upper bound would allow b = a and c = ⊤,
forcing even the middle element of a three-element chain to be complemented. -/
theorem inf_preserves_iff [DistribLattice α] [BoundedOrder α] (a : α) :
    (∀ b c, CompletelyBelow a c → CompletelyBelow b c →
      CompletelyBelow (a ⊓ b) (a ⊓ c)) ↔ IsComplementedElem a := by
  constructor
  · intro h
    exact self_iff.mp (by simpa using h a ⊤ self_top self_top)
  exact fun ha _ _ _ hb => inf_completelyBelow_of_completelyBelow ha hb

/-- The unrestricted meet rule would force every element to be complemented. -/
theorem meet_rule_forces_complements [DistribLattice α] [BoundedOrder α]
    (rule : ∀ a b c : α, CompletelyBelow a c → CompletelyBelow b c →
      CompletelyBelow (a ⊓ b) (a ⊓ c)) (a : α) : IsComplementedElem a :=
  (inf_preserves_iff a).mp (rule a)

end CompletelyBelow

namespace CompletelyBelow

variable [Order.Frame α]

/-- Pseudocomplement flip: `a ≺≺σ b → bᶜ ≺≺σ aᶜ`. -/
theorem compl_flip {a b : α} (h : CompletelyBelow a b) :
    CompletelyBelow (bᶜ) (aᶜ) := by
  obtain ⟨R, hab, hsub, hint⟩ := h
  refine ⟨fun u v => ∃ p q, R p q ∧ u = qᶜ ∧ v = pᶜ,
    ⟨a, b, hab, rfl, rfl⟩, ?_, ?_⟩
  · rintro u v ⟨p, q, hR, rfl, rfl⟩
    exact (hsub p q hR).compl_flip
  · rintro u v ⟨p, q, hR, rfl, rfl⟩
    obtain ⟨z, hpz, hzq⟩ := hint p q hR
    exact ⟨zᶜ, ⟨z, q, hzq, rfl, rfl⟩, ⟨p, z, hpz, rfl, rfl⟩⟩

end CompletelyBelow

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
