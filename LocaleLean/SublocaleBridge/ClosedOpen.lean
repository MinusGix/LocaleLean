/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import Mathlib.Order.Sublocale

/-!
# Closed and open nuclei

For `α : Order.Frame` and `a : α`:

* `Nucleus.closed a : x ↦ a ⊔ x`         (fixed points: `{x | a ≤ x}`)
* `Nucleus.open a : x ↦ a ⇨ x`           (fixed points: `{x | a ⇨ x = x}`)

These are complementary in `Nucleus α` (Picado–Pultr, §III.6).

`Nucleus.closed : α → Nucleus α` is an order embedding preserving arbitrary
joins.
-/

universe u

variable {α : Type u} [Order.Frame α]

namespace Nucleus

/-- The closed nucleus `c_a : x ↦ a ⊔ x`. -/
@[simps]
def closed (a : α) : Nucleus α where
  toFun x := a ⊔ x
  map_inf' x y := by rw [sup_inf_left]
  idempotent' x := by rw [← sup_assoc, sup_idem]
  le_apply' x := le_sup_right

/-- The open nucleus `o_a : x ↦ a ⇨ x`. -/
@[simps]
def «open» (a : α) : Nucleus α where
  toFun x := a ⇨ x
  map_inf' x y := himp_inf_distrib a x y
  idempotent' x := by rw [himp_himp, inf_idem]
  le_apply' _ := le_himp

/-! ### Complementarity of `closed a` and `open a` -/

/-- Pointwise meet: `(a ⊔ x) ⊓ (a ⇨ x) = x`. Hence `closed a ⊓ open a = ⊥`
(the identity nucleus). -/
theorem closed_inf_open (a : α) : closed a ⊓ «open» a = ⊥ := by
  ext x
  change (a ⊔ x) ⊓ (a ⇨ x) = x
  calc (a ⊔ x) ⊓ (a ⇨ x)
      = (a ⊓ (a ⇨ x)) ⊔ (x ⊓ (a ⇨ x)) := by rw [inf_sup_right]
    _ = (a ⊓ x) ⊔ x := by rw [inf_himp, inf_of_le_left le_himp]
    _ = x := by rw [sup_of_le_right inf_le_right]

/-- Sup in `Nucleus α`: `closed a ⊔ open a = ⊤` (the constant-`⊤` nucleus).

**Proof.** Let `n := closed a ⊔ open a`. Then `n ≥ closed a` and `n ≥ open a`.
Applying `n ≥ open a` at `a`: `n a ≥ a ⇨ a = ⊤`, so `n a = ⊤`. For any `x`,
`n x ≥ (closed a) x = a ⊔ x ≥ a`; monotonicity + idempotency give
`n x = n (n x) ≥ n a = ⊤`. -/
theorem closed_sup_open (a : α) : closed a ⊔ «open» a = ⊤ := by
  refine le_antisymm le_top ?_
  intro x
  set n : Nucleus α := closed a ⊔ «open» a with hn_def
  have h1 : closed a ≤ n := le_sup_left
  have h2 : «open» a ≤ n := le_sup_right
  have hna : n a = ⊤ := by
    have := h2 a
    simp only [open_apply, himp_self] at this
    exact top_le_iff.mp this
  have hax : a ≤ n x := by
    have := h1 x
    simp only [closed_apply] at this
    exact le_sup_left.trans this
  have hmon : n a ≤ n (n x) := n.monotone hax
  rw [hna, n.idempotent] at hmon
  exact le_trans (by simp) hmon

theorem isCompl_closed_open (a : α) : IsCompl (closed a) («open» a) :=
  ⟨disjoint_iff.mpr (closed_inf_open a), codisjoint_iff.mpr (closed_sup_open a)⟩

/-! ### Order embedding and join preservation -/

theorem closed_mono : Monotone (closed (α := α)) :=
  fun _ _ hab x => sup_le_sup_right hab x

theorem closed_le_closed_iff {a b : α} : closed a ≤ closed b ↔ a ≤ b := by
  refine ⟨fun h => ?_, fun h => closed_mono h⟩
  have := h ⊥
  simpa [closed] using this

theorem closed_injective : Function.Injective (closed (α := α)) := fun a b h => by
  have h1 : a ≤ b := closed_le_closed_iff.mp h.le
  have h2 : b ≤ a := closed_le_closed_iff.mp h.ge
  exact le_antisymm h1 h2

/-- `closed` preserves arbitrary joins. -/
theorem closed_sSup (S : Set α) :
    sSup (closed '' S) = closed (sSup S) := by
  refine le_antisymm ?_ ?_
  · exact sSup_le (by rintro _ ⟨a, haS, rfl⟩; exact closed_mono (le_sSup haS))
  · intro x
    change sSup S ⊔ x ≤ (sSup (closed '' S)) x
    refine sup_le ?_ ?_
    · refine sSup_le fun a haS => ?_
      have hle : closed a ≤ sSup (closed '' S) := le_sSup ⟨a, haS, rfl⟩
      have : (closed a) x ≤ (sSup (closed '' S)) x := hle x
      simp only [closed_apply] at this
      exact le_sup_left.trans this
    · exact Nucleus.le_apply

end Nucleus
