/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LocaleLean.SigmaSublocale
import LocaleLean.PullbackSublocale

/-!
# Manuell §2.5 — Principal congruences

We translate Manuell's Lemmas 2.17, 2.21 and Corollaries 2.18, 2.19 to our
Simpson-style `SigmaSublocale` ordering.

Manuell works with the congruence lattice `ℂL` (smaller congruence = lower).
Our `SigmaSublocale α` uses the **dual** (sublocale) order: larger sublocale =
fewer identifications. Consequently Manuell's `∧` (congruence meet) corresponds
to our `⊔`, and Manuell's `∨` (congruence join) to our `⊓`. Under this
translation:

  * Manuell `⟨(a,b)⟩`    = our `principalCongr a b`
  * Manuell `∇_a` (closed) = our `closedSub a`
  * Manuell `∆_a` (open)   = our `openSub a`
  * Manuell `⟨(a,b)⟩ = ∇_b ∧ ∆_a` (for `a ≤ b`) → `principalCongr a b = closedSub b ⊔ openSub a`

TODO: generalize to κ-frames. Currently σ-frame (κ = ω₁) only.
-/

namespace SigmaSublocale

variable {α : Type*} [SigmaFrame α]

/-! ### Lemma 2.17: principal = closed meet open (Manuell's meet is our join) -/

/-- Easy direction of Manuell Lemma 2.17: the join of `closedSub b` and `openSub a`
relates `a` to `b` when `a ≤ b`, so it is `≤ principalCongr a b` in the sublocale
order. -/
theorem closedSub_sup_openSub_le_principalCongr {a b : α} (hab : a ≤ b) :
    closedSub b ⊔ openSub a ≤ principalCongr a b := by
  refine le_principalCongr_iff.mpr ?_
  refine (sup_rel _ _ _ _).mpr ⟨?_, ?_⟩
  · change a ⊔ b = b ⊔ b
    rw [sup_of_le_right hab, sup_idem]
  · change a ⊓ a = b ⊓ a
    rw [inf_idem, inf_of_le_right hab]

/-- Hard direction of Manuell Lemma 2.17. Given `x ⊔ b = y ⊔ b` (from `closedSub b`)
and `x ⊓ a = y ⊓ a` (from `openSub a`) together with `a ≤ b`, derive `x ≡ y` in the
principal congruence `⟨(a, b)⟩`, following Manuell's calculation (p16). -/
theorem principalCongr_le_closedSub_sup_openSub (a b : α) :
    principalCongr a b ≤ closedSub b ⊔ openSub a := by
  intro x y hxy
  obtain ⟨hclosed, hopen⟩ := (sup_rel _ _ _ _).mp hxy
  change x ⊔ b = y ⊔ b at hclosed
  change x ⊓ a = y ⊓ a at hopen
  set P := principalCongr a b
  have hab_P : a ≡ b [σmod P] := principalCongr_rel a b
  -- x ⊓ a ≡ x ⊓ b [σmod P]
  have hxa_xb : x ⊓ a ≡ x ⊓ b [σmod P] := P.inf_congr (P.refl x) hab_P
  -- y ⊓ a ≡ y ⊓ b [σmod P]
  have hya_yb : y ⊓ a ≡ y ⊓ b [σmod P] := P.inf_congr (P.refl y) hab_P
  -- x ⊓ b ≡ y ⊓ b [σmod P] via transitivity through x ⊓ a = y ⊓ a
  have hxb_yb : x ⊓ b ≡ y ⊓ b [σmod P] := by
    refine P.trans (P.symm hxa_xb) (P.trans ?_ hya_yb)
    rw [hopen]
    exact P.refl _
  -- Sup both sides by x ⊓ y: (x ⊓ y) ⊔ (x ⊓ b) ≡ (x ⊓ y) ⊔ (y ⊓ b)
  have hstep : (x ⊓ y) ⊔ (x ⊓ b) ≡ (x ⊓ y) ⊔ (y ⊓ b) [σmod P] :=
    P.sup_congr (P.refl _) hxb_yb
  -- Simplify LHS to x and RHS to y using distributivity, hclosed, and absorption.
  have hL : (x ⊓ y) ⊔ (x ⊓ b) = x := by
    have : (x ⊓ y) ⊔ (x ⊓ b) = x ⊓ (y ⊔ b) := (inf_sup_left x y b).symm
    rw [this, ← hclosed, inf_sup_self]
  have hR : (x ⊓ y) ⊔ (y ⊓ b) = y := by
    have : (x ⊓ y) ⊔ (y ⊓ b) = y ⊓ (x ⊔ b) := by
      rw [inf_comm x y, inf_sup_left]
    rw [this, hclosed, inf_sup_self]
  rw [hL, hR] at hstep
  exact hstep

/-- **Manuell Lemma 2.17.** For `a ≤ b`, the principal congruence on `(a, b)` equals
the join (in sublocale order; Manuell's congruence-lattice meet) of the closed
congruence `∇_b` and the open congruence `∆_a`. -/
theorem principalCongr_eq_closedSub_sup_openSub {a b : α} (hab : a ≤ b) :
    principalCongr a b = closedSub b ⊔ openSub a :=
  le_antisymm
    (principalCongr_le_closedSub_sup_openSub a b)
    (closedSub_sup_openSub_le_principalCongr hab)

/-! ### Corollary 2.18 (already in `PullbackSublocale.eq_sInf_principalCongr`) -/

/-- **Manuell Corollary 2.18.** Re-export: every σ-sublocale is the generated
join (meet in Manuell's order) of its principal congruences. -/
theorem eq_generated_join_of_principal (Z : SigmaSublocale α) :
    Z = InfSet.sInf {W | ∃ a b, Z.rel a b ∧ W = principalCongr a b} :=
  eq_sInf_principalCongr Z

/-! ### Corollary 2.19 — complementarity of `∇_a` and `∆_a` -/

/-- **Manuell Corollary 2.19, meet side.** `openSub a ⊓ closedSub a = ⊥` in the
sublocale order (the two sublocales together fill the space). -/
theorem closedSub_inf_openSub (a : α) : openSub a ⊓ closedSub a = ⊥ :=
  openSub_inf_closedSub_eq_bot a

/-- **Manuell Corollary 2.19, join side.** `openSub a ⊔ closedSub a = ⊤` in the
sublocale order (their sublocale intersection is empty in sublocale terms, i.e.
the congruence meet is identity). -/
theorem closedSub_sup_openSub_eq_top (a : α) : openSub a ⊔ closedSub a = ⊤ :=
  openSub_sup_closedSub a

/-! ### Lemma 2.21 — arithmetic of principal congruences

Under our order dualization:
  * `∇_{a∧b} = ∇_a ∧ ∇_b`   → `closedSub (a ⊓ b) = closedSub a ⊔ closedSub b`
  * `∆_{a∧b} = ∆_a ∨ ∆_b`   → `openSub   (a ⊓ b) = openSub a   ⊓ openSub b` ?
  * `∇_{⋁_α} = ⋁ ∇_α`       → `closedSub (⋁σ f) = iInf (closedSub ∘ f)`
  * `∆_{⋁_α} = ⋀ ∆_α`       → `openSub   (⋁σ f) = iSup (openSub ∘ f)`

The first and last are already in `SigmaSublocale` as `closedSub_inf` and
`openSub_σSup`. We provide re-exports under Manuell-flavoured names and add the
two that are missing.
-/

/-- **Manuell Lemma 2.21.i.** Re-export of `closedSub_inf`. -/
theorem closedSub_inf_manuell (W₁ W₂ : α) :
    closedSub (W₁ ⊓ W₂) = closedSub W₁ ⊔ closedSub W₂ :=
  closedSub_inf W₁ W₂

/-- **Manuell Lemma 2.21.ii.** `openSub (a ⊔ b) = openSub a ⊔ openSub b` — re-export
of `openSub_sup` (dualized: Manuell's `∆_{a∧b} = ∆_a ∨ ∆_b` but under the sublocale
order, the relevant identity is `openSub (a ⊔ b) = openSub a ⊔ openSub b`). -/
theorem openSub_sup_manuell (W₁ W₂ : α) :
    openSub (W₁ ⊔ W₂) = openSub W₁ ⊔ openSub W₂ :=
  openSub_sup W₁ W₂

/-- **Manuell Lemma 2.21.iii.** `openSub (⋁σ f) = ⨆ openSub (f i)` — re-export of
`openSub_σSup` through `iSup_eq_sSup`. -/
theorem openSub_σSup_iSup (f : ℕ → α) :
    openSub (SigmaCompleteLattice.σSup f) = SigmaSublocale.iSup (openSub ∘ f) :=
  openSub_σSup f

/-- **Manuell Lemma 2.21.iv.** `closedSub (⋁σ f) = ⨅ closedSub (f i)`. -/
theorem closedSub_σSup_iInf (f : ℕ → α) :
    closedSub (SigmaCompleteLattice.σSup f) = SigmaSublocale.iInf (closedSub ∘ f) := by
  apply le_antisymm
  · refine SigmaSublocale.le_iInf _ _ ?_
    intro i
    exact closedSub_σSup_le f i
  · refine le_closedSub_σSup f _ ?_
    intro i
    exact SigmaSublocale.iInf_le (closedSub ∘ f) i

end SigmaSublocale
