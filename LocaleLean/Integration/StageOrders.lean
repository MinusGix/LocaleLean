/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import Mathlib.Order.Hom.Basic
import Mathlib.Order.Hom.Set

/-! # Two orders defined solely from transition maps

The first identifies elements whose images eventually agree and uses
eventual comparison. Its representation by lower sets needs no choice
of representative. The second encodes coherence for the left adjoints,
using only the given maps and comparisons.
-/

namespace Order
noncomputable section
variable {ι : Type*} [Preorder ι] {P : ι → Type*} [∀ i, PartialOrder (P i)]
  (t : ∀ i j, i ≤ j → P i → P j)

abbrev CompatibleSections := {B : ∀ i, P i // ∀ i j (h : i ≤ j) x, B i ≤ x ↔ B j ≤ t i j h x}

namespace StageOrder

def later (a b : Σ i, P i) :=
  ∃ k, ∃ h : a.1 ≤ k, ∃ l : b.1 ≤ k, t _ k h a.2 ≤ t _ k l b.2

def below (b : Σ i, P i) : Set (Σ i, P i) := {a | later t a b}

end StageOrder

/-- The direct limit order for directed systems. -/
abbrev StageOrder := ↥(Set.range (StageOrder.below t))

namespace StageOrder

def atStage (i : ι) (x : P i) : StageOrder t := ⟨_,Set.mem_range_self ⟨i,x⟩⟩

variable {R : Type*} [PartialOrder R] (g : (Σ i, P i) → R)
  (onto : Function.Surjective g) (e : ∀ a b, g a ≤ g b ↔ later t a b)

include onto e in
theorem mem (x : R) : {a | g a ≤ x} ∈ Set.range (below t) := by
  obtain ⟨b,rfl⟩ := onto x
  exact ⟨b,Set.ext fun a => (e a b).symm⟩

def iso : R ≃o StageOrder t :=
  OrderIso.ofSurjective (OrderEmbedding.ofMapLEIff
    (fun x => (⟨_,mem t g onto e x⟩ : StageOrder t))
    (by
      intro x y
      obtain ⟨a,rfl⟩ := onto x
      exact ⟨fun h => h (show a ∈ {b | g b ≤ g a} from le_rfl),
        fun l _ r => le_trans r l⟩))
    (by
      rintro ⟨_,b,rfl⟩
      exact ⟨g b,Subtype.ext (Set.ext fun a => e a b)⟩)

theorem iso_apply (a : Σ i, P i) :
    iso t g onto e (g a) = atStage t a.1 a.2 :=
  Subtype.ext (Set.ext fun b => e b a)

end StageOrder
end
end Order
