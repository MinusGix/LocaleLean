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

/-! ### Lemma 2.27 — full σ-frame isomorphism

We now build the σ-frame iso `(α/Y) / closedSub [a] ≅ α/(Y ⊓ closedSub a)`
explicitly, as two mutually inverse σ-frame homomorphisms. -/

namespace Lemma_2_27

open SigmaSublocale.Quotient

variable (Y : SigmaSublocale α) (a : α)

/-- The closed σ-sublocale of `Y.Quotient` cut out by `[a]`. -/
noncomputable abbrev closedSubMk : SigmaSublocale Y.Quotient := closedSub (mkHom Y a)

/-- The composite `α →σ Y.Quotient →σ (closedSubMk Y a).Quotient`. -/
noncomputable def composite : α →σ (closedSubMk Y a).Quotient :=
  (mkHom (closedSubMk Y a)).comp (mkHom Y)

theorem composite_apply (x : α) :
    composite Y a x = mk _ (mk Y x) := rfl

/-- The composite respects the `Y ⊓ closedSub a`-relation, so descends to a
σ-frame hom out of `(Y ⊓ closedSub a).Quotient`. -/
theorem composite_respects {x y : α} (hxy : (Y ⊓ closedSub a).rel x y) :
    composite Y a x = composite Y a y := by
  show mk _ (mk Y x) = mk _ (mk Y y)
  rw [mk_eq_mk]
  exact (closedSub_mk_rel_eq_inf Y a x y).mpr hxy

/-- Forward direction of Lemma 2.27. -/
noncomputable def forward : (Y ⊓ closedSub a).Quotient →σ (closedSubMk Y a).Quotient :=
  descend (composite Y a) (composite_respects Y a)

@[simp] theorem forward_mk (x : α) :
    forward Y a (mk _ x) = mk _ (mk Y x) := rfl

/-- The single-quotient hom `α →σ (Y ⊓ closedSub a).Quotient` respects `Y`'s
relation (since `Y ⊓ closedSub a ≤ Y` makes `Y.rel` a subset of the bigger
relation), so descends to a σ-frame hom out of `Y.Quotient`. -/
noncomputable def fromQuotient : Y.Quotient →σ (Y ⊓ closedSub a).Quotient :=
  descend (mkHom (Y ⊓ closedSub a))
    (fun {x y} h => mk_eq_mk.mpr ((inf_le_left : Y ⊓ closedSub a ≤ Y) x y h))

@[simp] theorem fromQuotient_mk (x : α) :
    fromQuotient Y a (mk Y x) = mk _ x := rfl

/-- The hom `Y.Quotient →σ (Y ⊓ closedSub a).Quotient` respects the
`closedSubMk Y a`-relation (the iterated-quotient relation matches the
single-quotient one by `closedSub_mk_rel_eq_inf`). -/
theorem fromQuotient_respects {u v : Y.Quotient}
    (huv : (closedSubMk Y a).rel u v) : fromQuotient Y a u = fromQuotient Y a v := by
  revert huv
  refine u.ind (fun x => ?_)
  refine v.ind (fun y => ?_)
  intro h
  show mk _ x = mk _ y
  rw [mk_eq_mk]
  exact (closedSub_mk_rel_eq_inf Y a x y).mp h

/-- Backward direction of Lemma 2.27. -/
noncomputable def backward : (closedSubMk Y a).Quotient →σ (Y ⊓ closedSub a).Quotient :=
  descend (fromQuotient Y a) (fromQuotient_respects Y a)

@[simp] theorem backward_mk_mk (x : α) :
    backward Y a (mk _ (mk Y x)) = mk _ x := rfl

/-- The two homs are mutually inverse. -/
theorem backward_forward (q : (Y ⊓ closedSub a).Quotient) :
    backward Y a (forward Y a q) = q := by
  refine q.ind (fun x => ?_)
  rw [forward_mk, backward_mk_mk]

theorem forward_backward (q : (closedSubMk Y a).Quotient) :
    forward Y a (backward Y a q) = q := by
  refine q.ind (fun u => ?_)
  refine u.ind (fun x => ?_)
  rw [backward_mk_mk, forward_mk]

end Lemma_2_27
