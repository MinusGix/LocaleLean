/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LocaleLean.SigmaFrame
import Mathlib.Order.CompleteBooleanAlgebra
import Mathlib.Data.Set.Countable
import Mathlib.Data.Set.Finite.Lattice

/-!
# Manuell §1.6 — Compact, Lindelöf, Noetherian frames

A frame `α` (here, an `Order.Frame`) and an element `a : α` admit κ-cover
properties:

* `IsCompactElem a`: every `S ⊆ α` with `a ≤ sSup S` has a finite subset
  `T ⊆ S` with `a ≤ sSup T`.
* `IsLindelofElem a`: same with countable `T`. (For us this is "κ-Lindelöf"
  with κ = ℵ₁; the Manuell `κ`-Lindelöf is parameterized.)
* `IsCompact α := IsCompactElem (⊤ : α)`.
* `IsLindelof α := IsLindelofElem (⊤ : α)`.
* `IsNoetherian α`: every element is compact.

Manuell observes that complemented elements of a κ-Lindelöf frame are
themselves κ-Lindelöf elements (`IsCompactElem.of_isCompl_of_isLindelof` and
the Lindelöf analogue).

## References

* Manuell, *Congruence frames of frames and κ-frames*, §1.6.
-/

universe u

variable {α : Type u}

namespace Frame

/-! ### Compact / Lindelöf elements -/

/-- An element `a` of a frame is *compact* if every cover has a finite subcover. -/
def IsCompactElem [Order.Frame α] (a : α) : Prop :=
  ∀ S : Set α, a ≤ sSup S → ∃ T : Set α, T ⊆ S ∧ T.Finite ∧ a ≤ sSup T

/-- An element `a` of a frame is *Lindelöf* (κ = ℵ₁ case of Manuell's
κ-Lindelöf) if every cover has a countable subcover. -/
def IsLindelofElem [Order.Frame α] (a : α) : Prop :=
  ∀ S : Set α, a ≤ sSup S → ∃ T : Set α, T ⊆ S ∧ T.Countable ∧ a ≤ sSup T

theorem IsCompactElem.isLindelof [Order.Frame α] {a : α}
    (h : IsCompactElem a) : IsLindelofElem a := fun S hS => by
  obtain ⟨T, hTS, hTfin, hT⟩ := h S hS
  exact ⟨T, hTS, hTfin.countable, hT⟩

/-! ### Frame-level conditions -/

/-- A frame is *compact* if its top element is compact. -/
def IsCompact (α : Type u) [Order.Frame α] : Prop := IsCompactElem (⊤ : α)

/-- A frame is *Lindelöf* if its top element is Lindelöf. -/
def IsLindelof (α : Type u) [Order.Frame α] : Prop := IsLindelofElem (⊤ : α)

/-- A frame is *Noetherian* if every element is compact. -/
def IsNoetherian (α : Type u) [Order.Frame α] : Prop := ∀ a : α, IsCompactElem a

theorem IsCompact.toIsLindelof [Order.Frame α] (h : IsCompact α) :
    IsLindelof α :=
  IsCompactElem.isLindelof (a := (⊤ : α)) h

theorem IsNoetherian.isCompact [Order.Frame α] (h : IsNoetherian α) :
    IsCompact α := h ⊤

/-! ### Complemented elements inherit the cover property -/

/-- A complemented element of a Lindelöf frame is itself a Lindelöf element. -/
theorem IsLindelofElem.of_isCompl_of_isLindelof [Order.Frame α] {a b : α}
    (hcompl : IsCompl a b) (hTop : IsLindelof α) : IsLindelofElem a := by
  intro S hS
  -- Add `b` to the family: `⊤ = a ⊔ b ≤ b ⊔ sSup S = sSup (insert b S)`.
  have hcover : (⊤ : α) ≤ sSup (insert b S) := by
    rw [← hcompl.sup_eq_top]
    refine sup_le ?_ ?_
    · exact hS.trans (sSup_le_sSup (Set.subset_insert _ _))
    · exact le_sSup (Set.mem_insert _ _)
  obtain ⟨T, hTsub, hTcount, hT⟩ := hTop _ hcover
  -- Restrict `T` to `S`.
  refine ⟨T ∩ S, Set.inter_subset_right, hTcount.mono Set.inter_subset_left, ?_⟩
  -- `a = a ⊓ ⊤ ≤ a ⊓ (b ⊔ sSup (T ∩ S)) = (a ⊓ b) ⊔ (a ⊓ sSup (T ∩ S)) = a ⊓ sSup (T ∩ S)`.
  have hT' : (⊤ : α) ≤ b ⊔ sSup (T ∩ S) := by
    refine hT.trans ?_
    -- `sSup T ≤ b ⊔ sSup (T ∩ S)`: split `T = (T ∩ {b}) ∪ (T ∩ S)`-style argument.
    refine sSup_le (fun x hxT => ?_)
    rcases hTsub hxT with rfl | hxS
    · exact le_sup_left
    · exact le_sup_of_le_right (le_sSup ⟨hxT, hxS⟩)
  calc a = a ⊓ ⊤ := (inf_top_eq a).symm
    _ ≤ a ⊓ (b ⊔ sSup (T ∩ S)) := inf_le_inf_left a hT'
    _ = (a ⊓ b) ⊔ (a ⊓ sSup (T ∩ S)) := inf_sup_left a b _
    _ = ⊥ ⊔ (a ⊓ sSup (T ∩ S)) := by rw [hcompl.inf_eq_bot]
    _ = a ⊓ sSup (T ∩ S) := bot_sup_eq _
    _ ≤ sSup (T ∩ S) := inf_le_right

/-- A complemented element of a compact frame is itself a compact element. -/
theorem IsCompactElem.of_isCompl_of_isCompact [Order.Frame α] {a b : α}
    (hcompl : IsCompl a b) (hTop : IsCompact α) : IsCompactElem a := by
  intro S hS
  have hcover : (⊤ : α) ≤ sSup (insert b S) := by
    rw [← hcompl.sup_eq_top]
    refine sup_le ?_ ?_
    · exact hS.trans (sSup_le_sSup (Set.subset_insert _ _))
    · exact le_sSup (Set.mem_insert _ _)
  obtain ⟨T, hTsub, hTfin, hT⟩ := hTop _ hcover
  refine ⟨T ∩ S, Set.inter_subset_right, hTfin.subset Set.inter_subset_left, ?_⟩
  have hT' : (⊤ : α) ≤ b ⊔ sSup (T ∩ S) := by
    refine hT.trans ?_
    refine sSup_le (fun x hxT => ?_)
    rcases hTsub hxT with rfl | hxS
    · exact le_sup_left
    · exact le_sup_of_le_right (le_sSup ⟨hxT, hxS⟩)
  calc a = a ⊓ ⊤ := (inf_top_eq a).symm
    _ ≤ a ⊓ (b ⊔ sSup (T ∩ S)) := inf_le_inf_left a hT'
    _ = (a ⊓ b) ⊔ (a ⊓ sSup (T ∩ S)) := inf_sup_left a b _
    _ = ⊥ ⊔ (a ⊓ sSup (T ∩ S)) := by rw [hcompl.inf_eq_bot]
    _ = a ⊓ sSup (T ∩ S) := bot_sup_eq _
    _ ≤ sSup (T ∩ S) := inf_le_right

/-! ### Closure under joins -/

/-- A countable join of Lindelöf elements is Lindelöf. -/
theorem IsLindelofElem.σSup [Order.Frame α] (f : ℕ → α)
    (h : ∀ n, IsLindelofElem (f n)) : IsLindelofElem (⨆ n, f n) := by
  intro S hS
  -- For each n, pick a countable cover `T n ⊆ S` of `f n`.
  choose T hTsub hTcnt hTcov using
    (fun n => h n S (le_trans (le_iSup f n) hS))
  refine ⟨⋃ n, T n, Set.iUnion_subset hTsub,
         Set.countable_iUnion hTcnt, ?_⟩
  refine iSup_le (fun n => (hTcov n).trans ?_)
  exact sSup_le_sSup (Set.subset_iUnion T n)

/-- Binary join of compact elements is compact. -/
theorem IsCompactElem.sup [Order.Frame α] {a b : α}
    (ha : IsCompactElem a) (hb : IsCompactElem b) : IsCompactElem (a ⊔ b) := by
  intro S hS
  obtain ⟨Ta, hTaS, hTaF, hTa⟩ := ha S (le_sup_left.trans hS)
  obtain ⟨Tb, hTbS, hTbF, hTb⟩ := hb S (le_sup_right.trans hS)
  refine ⟨Ta ∪ Tb, Set.union_subset hTaS hTbS, hTaF.union hTbF, ?_⟩
  refine sup_le ?_ ?_
  · exact hTa.trans (sSup_le_sSup Set.subset_union_left)
  · exact hTb.trans (sSup_le_sSup Set.subset_union_right)

/-- Binary join of Lindelöf elements is Lindelöf. -/
theorem IsLindelofElem.sup [Order.Frame α] {a b : α}
    (ha : IsLindelofElem a) (hb : IsLindelofElem b) : IsLindelofElem (a ⊔ b) := by
  intro S hS
  obtain ⟨Ta, hTaS, hTaC, hTa⟩ := ha S (le_sup_left.trans hS)
  obtain ⟨Tb, hTbS, hTbC, hTb⟩ := hb S (le_sup_right.trans hS)
  refine ⟨Ta ∪ Tb, Set.union_subset hTaS hTbS, hTaC.union hTbC, ?_⟩
  refine sup_le ?_ ?_
  · exact hTa.trans (sSup_le_sSup Set.subset_union_left)
  · exact hTb.trans (sSup_le_sSup Set.subset_union_right)

/-! ### Transport along order isomorphisms -/

/-- `IsLindelof` transports along a frame order isomorphism. -/
theorem IsLindelof.orderIso {β : Type*} [Order.Frame α] [Order.Frame β]
    (e : α ≃o β) (h : IsLindelof α) : IsLindelof β := by
  intro S hS
  have h' : (⊤ : α) ≤ sSup (e.symm '' S) := by
    rw [← e.symm.map_top, sSup_image, ← e.symm.map_sSup]
    exact e.symm.monotone hS
  obtain ⟨T, hTsub, hTcnt, hTcov⟩ := h _ h'
  refine ⟨e '' T, ?_, hTcnt.image _, ?_⟩
  · rintro _ ⟨x, hxT, rfl⟩
    obtain ⟨y, hyS, hy⟩ := hTsub hxT
    rw [← hy, e.apply_symm_apply]
    exact hyS
  · rw [← e.map_top, sSup_image, ← e.map_sSup]
    exact e.monotone hTcov

end Frame
