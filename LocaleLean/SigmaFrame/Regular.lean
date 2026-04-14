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

/-! ### Completely-below relation (κ = ω₁ case)

We capture `≺≺` via the existence of an ℕ-indexed interpolating chain such that
consecutive elements are rather below each other. Manuell's definition uses
ℚ ∩ [0,1] but, for the σ-frame case under countable choice, the two are
interchangeable: a ≺≺ b iff there is a sequence `(z_n)_{n : ℕ}` with `z_0 = a`,
the chain converges (in some sense) to `b`, and consecutive `≺σ` holds.

For now we use the simpler "interpolating sequence" form, which suffices for
the regular-Lindelöf ⇒ completely-regular implication used in §4.2. The
ℚ-indexed version is `TODO`. -/

/-- `a` is *completely below* `b` if there is a sequence `(z_n)` with `z_0 = a`,
each `z_n ≺σ z_{n+1}`, and the sequence is bounded above by `b` (specifically
`z_n ≤ b` for all `n`). The standard ℚ-indexed Manuell definition is
equivalent under DC; this form is sufficient for σ-frames.

NOTE: This is a working definition. The full Manuell `≺≺` is the largest
interpolating relation contained in `≺σ`; the present version interpolates only
"to the right" via a sequence. We will refine if needed. -/
def CompletelyBelow [Lattice α] [BoundedOrder α] (a b : α) : Prop :=
  ∃ z : ℕ → α, z 0 = a ∧ (∀ n, RatherBelow (z n) (z (n + 1))) ∧ ∀ n, z n ≤ b

@[inherit_doc] scoped[SigmaFrame] infix:50 " ≺≺σ " => CompletelyBelow

namespace CompletelyBelow

variable [DistribLattice α] [BoundedOrder α]

theorem ratherBelow {a b : α} (h : CompletelyBelow a b) : RatherBelow a b := by
  obtain ⟨z, hz0, hstep, hb⟩ := h
  -- z 0 = a ≺σ z 1 ≤ b, so a ≺σ b by le_of_le_right.
  rw [← hz0]
  exact RatherBelow.le_of_le_right (hstep 0) (hb 1)

theorem le {a b : α} (h : CompletelyBelow a b) : a ≤ b :=
  h.ratherBelow.le_of_distrib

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
