/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LocaleLean.Congruence.Principal
import LocaleLean.SigmaFrame.Quotient

/-!
# Manuell §2.5 — Lemmas 2.16, 2.27 and Cor 2.28

* **Lemma 2.16**: explicit description of the meet `closedSub a ⊓ Y` (Manuell's
  congruence join `∇_a ∨ C`). Already established at the σ-sublocale level as
  `SigmaSublocale.closedSub_inf_rel` / `openSub_inf_rel`. Re-exposed here under
  Manuell-flavoured names.
* **Cor 2.28**: `closedSub a ⊓ Y = closedSub b ⊓ Y ↔ Y.rel a b`.
* **Lemma 2.27** (relation form): in the two-step quotient `(α/Y)/closedSub [a]`,
  the relation reduces to `Y.rel (x ⊔ a) (y ⊔ a)`, matching the one-step quotient
  `α/(Y ⊓ closedSub a)` exactly. The full σ-frame iso is built on top of this.

## References

* Manuell, *Congruence frames of frames and κ-frames*, Lemmas 2.16, 2.27,
  Cor 2.28.
-/

universe u

open SigmaSublocale

variable {α : Type u} [SigmaFrame α]

/-! ### Manuell aliases for Lemma 2.16 -/

/-- **Manuell Lemma 2.16, closed half** (translated): `closedSub a ⊓ Y` relates
`x ↔ y` iff `Y` relates `x ⊔ a ↔ y ⊔ a`. -/
theorem manuell_2_16_closed (a : α) (Y : SigmaSublocale α) (x y : α) :
    (closedSub a ⊓ Y).rel x y ↔ Y.rel (x ⊔ a) (y ⊔ a) :=
  closedSub_inf_rel a Y x y

/-- **Manuell Lemma 2.16, open half** (translated): `openSub a ⊓ Y` relates
`x ↔ y` iff `Y` relates `x ⊓ a ↔ y ⊓ a`. -/
theorem manuell_2_16_open (a : α) (Y : SigmaSublocale α) (x y : α) :
    (openSub a ⊓ Y).rel x y ↔ Y.rel (x ⊓ a) (y ⊓ a) :=
  openSub_inf_rel a Y x y

/-! ### Cor 2.28 -/

private theorem absorb_left (a b : α) : (a ⊔ b) ⊔ a = a ⊔ b := by
  rw [sup_comm a b, sup_assoc, sup_idem]

private theorem absorb_right (a b : α) : (a ⊔ b) ⊔ b = a ⊔ b := by
  rw [sup_assoc, sup_idem]

/-- **Manuell Corollary 2.28** (translated): `closedSub a ⊓ Y = closedSub b ⊓ Y`
iff `Y` relates `a` and `b`.

The forward direction tests the equality at `(a, a ⊔ b)` and `(a ⊔ b, b)`,
producing `Y.rel a (a ⊔ b)` and `Y.rel (a ⊔ b) b` respectively, which compose
by transitivity to `Y.rel a b`. -/
theorem closedSub_inf_eq_iff_rel (Y : SigmaSublocale α) (a b : α) :
    closedSub a ⊓ Y = closedSub b ⊓ Y ↔ Y.rel a b := by
  refine ⟨fun h => ?_, fun hab => ?_⟩
  · -- Step A: `(closedSub b ⊓ Y).rel a (a ⊔ b)` holds trivially: it unfolds via
    -- Lemma 2.16 to `Y.rel (a ⊔ b) ((a ⊔ b) ⊔ b) = Y.rel (a ⊔ b) (a ⊔ b)` (refl).
    have hA_b : (closedSub b ⊓ Y).rel a (a ⊔ b) := by
      rw [manuell_2_16_closed, absorb_right]
      exact Y.refl _
    have hA_a : (closedSub a ⊓ Y).rel a (a ⊔ b) := h ▸ hA_b
    have h_a_ab : Y.rel a (a ⊔ b) := by
      have := hA_a
      rw [manuell_2_16_closed, sup_idem, absorb_left] at this
      exact this
    -- Step B: symmetric — `(closedSub a ⊓ Y).rel (a ⊔ b) b` is trivial.
    have hB_a : (closedSub a ⊓ Y).rel (a ⊔ b) b := by
      rw [manuell_2_16_closed, absorb_left, sup_comm b a]
      exact Y.refl _
    have hB_b : (closedSub b ⊓ Y).rel (a ⊔ b) b := h ▸ hB_a
    have h_ab_b : Y.rel (a ⊔ b) b := by
      have := hB_b
      rw [manuell_2_16_closed, absorb_right, sup_idem] at this
      exact this
    exact Y.trans h_a_ab h_ab_b
  · -- Reverse: Y.rel a b lets us replace a with b inside the closed-sub meet.
    apply SigmaSublocale.ext
    intro x y
    rw [manuell_2_16_closed, manuell_2_16_closed]
    have hxa_xb : Y.rel (x ⊔ a) (x ⊔ b) := Y.sup_congr (Y.refl x) hab
    have hya_yb : Y.rel (y ⊔ a) (y ⊔ b) := Y.sup_congr (Y.refl y) hab
    exact ⟨fun h => Y.trans (Y.symm hxa_xb) (Y.trans h hya_yb),
           fun h => Y.trans hxa_xb (Y.trans h (Y.symm hya_yb))⟩

/-! ### Lemma 2.27 (relation form) -/

/-- **Manuell Lemma 2.27** (relation form, translated): in the iterated quotient
`(α/Y) / closedSub (Y.mk a)`, the relation on representatives `Y.mk x, Y.mk y`
unfolds to `Y.rel (x ⊔ a) (y ⊔ a)` — the same relation as in the one-step
quotient `α/(Y ⊓ closedSub a)`. -/
theorem closedSub_mk_rel (Y : SigmaSublocale α) (a x y : α) :
    (closedSub (SigmaSublocale.Quotient.mkHom Y a)).rel
        (SigmaSublocale.Quotient.mkHom Y x) (SigmaSublocale.Quotient.mkHom Y y) ↔
      Y.rel (x ⊔ a) (y ⊔ a) := by
  -- closedSub w.rel u v ↔ u ⊔ w = v ⊔ w. In Y.Quotient, ⊔ is mk_sup, eq is mk_eq_mk.
  show SigmaSublocale.Quotient.mk Y x ⊔ SigmaSublocale.Quotient.mk Y a =
       SigmaSublocale.Quotient.mk Y y ⊔ SigmaSublocale.Quotient.mk Y a ↔ _
  rw [SigmaSublocale.Quotient.mk_sup, SigmaSublocale.Quotient.mk_sup,
      SigmaSublocale.Quotient.mk_eq_mk]

/-- **Lemma 2.27 corollary**: the iterated-quotient relation matches the
one-step quotient relation `Y ⊓ closedSub a` exactly. -/
theorem closedSub_mk_rel_eq_inf (Y : SigmaSublocale α) (a x y : α) :
    (closedSub (SigmaSublocale.Quotient.mkHom Y a)).rel
        (SigmaSublocale.Quotient.mkHom Y x) (SigmaSublocale.Quotient.mkHom Y y) ↔
      (Y ⊓ closedSub a).rel x y := by
  rw [closedSub_mk_rel, inf_comm, manuell_2_16_closed]
