/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LocaleLean.SigmaFrame.Lindelof

open Frame

/-!
# Manuell §1.8 — Coherent and κ-coherent frames

Manuell §1.8 (κ = ω₁ case for us):

* `K_κ L` is the join-semilattice of κ-Lindelöf elements of a frame `L`.
* A frame `L` is *κ-coherent* if `K_κ L` is a sub-κ-frame of `L` which
  generates `L` under arbitrary joins.
* A κ-frame hom is *κ-proper* if it sends κ-Lindelöf elements to κ-Lindelöf
  elements.

For `κ = ℵ₀` we drop the prefix and write `K(L)`, *coherent*, *proper*. Manuell
notes:

* "The κ-coherent frames are precisely the frames of the form `ℌ_κ L` for some
  κ-frame L."
* Compact zero-dimensional frames are coherent.
* Completely regular κ-Lindelöf frames are κ-coherent for κ ≥ ℵ₁.

We deliver the basic predicates here. Functorial properties (free κ-frame /
ℌ_κ adjunction, equivalence with κ-frames) are deferred.

## References

* Manuell, *Congruence frames of frames and κ-frames*, §1.8.
-/

universe u v

variable {α : Type u} {β : Type v}

/-- `K_κ L` (κ = ℵ₁ case): the set of σ-Lindelöf (countable-cover) elements of
a frame `α`. -/
def KLindelof (α : Type u) [Order.Frame α] : Set α := {a | IsLindelofElem a}

/-- `K(L)` (κ = ℵ₀): the set of compact elements. -/
def KCompact (α : Type u) [Order.Frame α] : Set α := {a | IsCompactElem a}

@[simp] theorem mem_KLindelof [Order.Frame α] {a : α} :
    a ∈ KLindelof α ↔ IsLindelofElem a := Iff.rfl

@[simp] theorem mem_KCompact [Order.Frame α] {a : α} :
    a ∈ KCompact α ↔ IsCompactElem a := Iff.rfl

/-- A frame is *σ-coherent* (κ-coherent for κ = ℵ₁) if its σ-Lindelöf elements
form a sub-σ-frame which generates the whole frame under arbitrary joins.

Concretely: every element of `α` is a `sSup` of σ-Lindelöf elements, and the
σ-Lindelöf elements are closed under finite meets (hence form a sub-σ-frame
together with the top, bottom, and σ-join closures inherited from `α`). -/
class IsσCoherent (α : Type u) [Order.Frame α] : Prop where
  /-- The top is σ-Lindelöf (i.e. `α` itself is σ-Lindelöf). -/
  isLindelof_top : IsLindelofElem (⊤ : α)
  /-- σ-Lindelöf elements are closed under binary meets. -/
  isLindelof_inf : ∀ {a b : α}, IsLindelofElem a → IsLindelofElem b →
    IsLindelofElem (a ⊓ b)
  /-- Every element is a `sSup` of σ-Lindelöf elements. -/
  exists_lindelof_cover : ∀ a : α, ∃ S : Set α, (∀ x ∈ S, IsLindelofElem x) ∧
    a = sSup S

/-- A frame is *coherent* (κ = ℵ₀) if its compact elements form a sub-σ-frame
generating the whole frame. -/
class IsCoherent (α : Type u) [Order.Frame α] : Prop where
  isCompact_top : IsCompactElem (⊤ : α)
  isCompact_inf : ∀ {a b : α}, IsCompactElem a → IsCompactElem b →
    IsCompactElem (a ⊓ b)
  exists_compact_cover : ∀ a : α, ∃ S : Set α, (∀ x ∈ S, IsCompactElem x) ∧
    a = sSup S

/-! ### κ-proper frame homomorphisms -/

/-- A frame hom `f : α → β` is *σ-proper* if it maps σ-Lindelöf elements to
σ-Lindelöf elements. -/
def IsσProper [Order.Frame α] [Order.Frame β] (f : α → β) : Prop :=
  ∀ a : α, IsLindelofElem a → IsLindelofElem (f a)

/-- A frame hom `f : α → β` is *proper* (κ = ℵ₀) if it maps compact elements
to compact elements. -/
def IsProper [Order.Frame α] [Order.Frame β] (f : α → β) : Prop :=
  ∀ a : α, IsCompactElem a → IsCompactElem (f a)
