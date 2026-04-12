/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LocaleLean.Congruence.Principal

/-!
# Manuell §2.7 — Congruence frame structure of `SigmaSublocale`

Manuell constructs the congruence κ-frame `𝔠L` as the free κ-frame on generators
`∇_a, △_a` subject to relations making `∇_•` a κ-frame homomorphism and to
`∇_a ∧ △_a = 0`, `∇_a ∨ △_a = 1`. Theorem 2.51 embeds `ℂL` into the
generalised-closed congruences of `𝔠L`, and Prop 2.55 asserts that `ℂL` is a
zero-dimensional frame.

We defer the free-κ-frame construction and focus on the structural consequence
that is accessible from existing machinery:

  **`SigmaSublocale α` is zero-dimensional in our sublocale order**:
  every σ-sublocale is a `sInf` (meet) of complemented elements — the
  principal congruences `principalCongr a b`, each of which is complemented
  via `openSub b ⊓ closedSub a`.

In Manuell's congruence order this translates to: every congruence is a `sSup`
(join) of complemented congruences `∇_b ∧ △_a`.

TODO: free σ-frame construction of `𝔠L`; Theorem 2.51 embedding; Cor 2.52.
-/

open SigmaSublocale

variable {α : Type*} [SigmaFrame α]

/-! ### Complementation of principal congruences -/

/-- `closedSub a` and `openSub a` are complementary σ-sublocales. -/
theorem closedSub_isCompl_openSub (a : α) : IsCompl (closedSub a) (openSub a) where
  disjoint := by
    refine disjoint_iff.mpr ?_
    rw [inf_comm]
    exact openSub_inf_closedSub_eq_bot a
  codisjoint := by
    refine codisjoint_iff.mpr ?_
    rw [sup_comm]
    exact openSub_sup_closedSub a

theorem openSub_isCompl_closedSub (a : α) : IsCompl (openSub a) (closedSub a) :=
  (closedSub_isCompl_openSub a).symm

/-- For `a ≤ b`, the principal congruence `principalCongr a b = closedSub b ⊔
openSub a` is complemented by `openSub b ⊓ closedSub a`. -/
theorem principalCongr_isCompl {a b : α} (hab : a ≤ b) :
    IsCompl (principalCongr a b) (openSub b ⊓ closedSub a) := by
  rw [principalCongr_eq_closedSub_sup_openSub hab]
  -- (closedSub b ⊔ openSub a) and (openSub b ⊓ closedSub a) are complements in
  -- the distributive bounded lattice SigmaSublocale α.
  constructor
  · refine disjoint_iff.mpr ?_
    -- (closedSub b ⊔ openSub a) ⊓ (openSub b ⊓ closedSub a)
    -- = (closedSub b ⊓ openSub b ⊓ closedSub a) ⊔ (openSub a ⊓ openSub b ⊓ closedSub a)
    -- each term has a complementary pair, so both are ⊥.
    rw [inf_sup_right]
    have h1 : closedSub b ⊓ (openSub b ⊓ closedSub a) = ⊥ := by
      rw [← inf_assoc, inf_comm (closedSub b) (openSub b)]
      rw [openSub_inf_closedSub_eq_bot b]
      exact bot_inf_eq _
    have h2 : openSub a ⊓ (openSub b ⊓ closedSub a) = ⊥ := by
      rw [show openSub a ⊓ (openSub b ⊓ closedSub a) = openSub b ⊓ (openSub a ⊓ closedSub a)
          by rw [← inf_assoc, ← inf_assoc, inf_comm (openSub a) (openSub b)]]
      rw [openSub_inf_closedSub_eq_bot a]
      exact inf_bot_eq _
    rw [h1, h2, bot_sup_eq]
  · refine codisjoint_iff.mpr ?_
    -- (closedSub b ⊔ openSub a) ⊔ (openSub b ⊓ closedSub a) = ⊤
    -- ≥ closedSub b ⊔ openSub b = ⊤? No: but ≥ (closedSub b ⊔ openSub b) ⊓ something.
    -- Cleaner: join with the complement bits.
    --   ((closedSub b ⊔ openSub a) ⊔ openSub b) ⊓ ((closedSub b ⊔ openSub a) ⊔ closedSub a)
    --   ≥ (closedSub b ⊔ openSub b) ⊓ (openSub a ⊔ closedSub a) = ⊤ ⊓ ⊤ = ⊤.
    rw [sup_inf_left]
    have h1 : closedSub b ⊔ openSub a ⊔ openSub b = ⊤ := by
      rw [sup_right_comm, sup_comm (closedSub b) (openSub b), openSub_sup_closedSub]
      exact top_sup_eq _
    have h2 : closedSub b ⊔ openSub a ⊔ closedSub a = ⊤ := by
      rw [sup_assoc, openSub_sup_closedSub]
      exact sup_top_eq _
    rw [h1, h2, top_inf_eq]

/-! ### Normalising the principal-congruence pair to `a ≤ b` -/

/-- A pair `(a, b)` is related by a σ-sublocale `Y` iff the normalised pair
`(a ⊓ b, a ⊔ b)` is. -/
theorem rel_iff_rel_inf_sup (Y : SigmaSublocale α) (a b : α) :
    Y.rel a b ↔ Y.rel (a ⊓ b) (a ⊔ b) := by
  refine ⟨fun hab => ?_, fun hab => ?_⟩
  · -- (a ⊓ b) ≡ (a ⊓ a) = a ≡ (a ⊔ b) via inf_congr/sup_congr with refl and hab.
    have h1 : Y.rel (a ⊓ b) a := by
      have : Y.rel (a ⊓ b) (a ⊓ a) := Y.inf_congr (Y.refl a) (Y.symm hab)
      simpa using this
    have h2 : Y.rel a (a ⊔ b) := by
      have : Y.rel (a ⊔ a) (a ⊔ b) := Y.sup_congr (Y.refl a) hab
      simpa using this
    exact Y.trans h1 h2
  · -- a = a⊓(a⊔b) ≡ a⊓(a⊓b) = a⊓b and b = b⊓(a⊔b) ≡ b⊓(a⊓b) = a⊓b.
    have h1 : Y.rel a (a ⊓ b) := by
      have h := Y.inf_congr (Y.refl a) hab
      have eL : a ⊓ (a ⊔ b) = a := inf_sup_self
      have eR : a ⊓ (a ⊓ b) = a ⊓ b := by rw [← inf_assoc, inf_idem]
      rw [eL, eR] at h; exact Y.symm h
    have h2 : Y.rel b (a ⊓ b) := by
      have h := Y.inf_congr (Y.refl b) hab
      have eL : b ⊓ (a ⊔ b) = b := inf_of_le_left le_sup_right
      have eR : b ⊓ (a ⊓ b) = a ⊓ b := by
        rw [inf_comm b (a ⊓ b), inf_assoc, inf_idem]
      rw [eL, eR] at h; exact Y.symm h
    exact Y.trans h1 (Y.symm h2)

/-- `principalCongr` is invariant under replacing `(a, b)` by `(a ⊓ b, a ⊔ b)`. -/
theorem principalCongr_eq_of_inf_sup (a b : α) :
    principalCongr a b = principalCongr (a ⊓ b) (a ⊔ b) := by
  apply le_antisymm <;> refine le_principalCongr_iff.mpr ?_
  · exact (rel_iff_rel_inf_sup _ a b).mp (principalCongr_rel a b)
  · exact (rel_iff_rel_inf_sup _ a b).mpr (principalCongr_rel (a ⊓ b) (a ⊔ b))

/-- Every principal congruence is complemented. -/
theorem principalCongr_isCompl_general (a b : α) :
    IsCompl (principalCongr a b) (openSub (a ⊔ b) ⊓ closedSub (a ⊓ b)) := by
  rw [principalCongr_eq_of_inf_sup]
  exact principalCongr_isCompl inf_le_sup

/-! ### Zero-dimensionality of `SigmaSublocale` -/

/-- **Prop 2.55 (in our dual order).** Every σ-sublocale is the `sInf` (meet) of
complemented σ-sublocales — specifically, the `sInf` of its principal
congruences, each of which is complemented by `principalCongr_isCompl`.

In Manuell's congruence order this says every congruence is a `sSup` of
complemented congruences. -/
theorem eq_sInf_complemented (Z : SigmaSublocale α) :
    ∃ S : Set (SigmaSublocale α), (∀ Y ∈ S, ∃ Y', IsCompl Y Y')
      ∧ Z = InfSet.sInf S := by
  refine ⟨{W | ∃ a b, Z.rel a b ∧ W = principalCongr a b}, ?_, eq_sInf_principalCongr Z⟩
  rintro _ ⟨a, b, _, rfl⟩
  exact ⟨openSub (a ⊔ b) ⊓ closedSub (a ⊓ b), principalCongr_isCompl_general a b⟩
