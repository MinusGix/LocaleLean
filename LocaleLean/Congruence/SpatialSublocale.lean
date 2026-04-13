/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LocaleLean.Congruence.Spatial
import LocaleLean.SigmaIdeal.Pullback

/-!
# Manuell Cor 4.12 — sublocale form

A σ-sublocale `Y` of `α` is *spatial* if the quotient σ-frame `Y.Quotient` is
spatial. Manuell's Cor 4.12 (translated to our sublocale order) characterizes
this purely in terms of primes of `α`:

  `IsSpatialσFrame Y.Quotient ↔ Y = sSup {clearCongr P | P prime ∧ clearCongr P ≤ Y}`

The proof reduces Lemma 4.11 (`IsSpatialσFrame ↔ sSup of clearCongr primes = ⊤`)
through the σ-ideal correspondence
`prime σ-ideals of Y.Quotient ↔ Y-saturated prime σ-ideals of α`
(`LocaleLean/SigmaIdeal/Pullback.lean`), using that `clearCongr P ≤ Y` is
equivalent to `P` being Y-saturated.

## References

* Manuell, *Congruence frames of frames and κ-frames*, Cor 4.12.
-/

universe u

open SigmaSublocale SigmaSublocale.IdealQuotient SigmaCompleteLattice

variable {α : Type u} [SigmaFrame α]

/-! ### `clearCongr P ≤ Y` ↔ Y-saturation of `P` -/

theorem clearCongr_le_iff_isSaturated (Y : SigmaSublocale α) (P : SigmaIdeal α) :
    clearCongr P ≤ Y ↔ SigmaIdeal.IsSaturatedBy P Y := by
  refine ⟨fun h a b hab => ?_, fun hsat a b hab => ?_⟩
  · -- `clearCongr P ≤ Y` means `Y.rel a b → (clearCongr P).rel a b`.
    -- Apply at `x = ⊤` to extract the membership iff.
    have := h a b hab ⊤
    simpa using this
  · -- `Y.rel a b → (clearCongr P).rel a b ↔ ∀ x, a ⊓ x ∈ P ↔ b ⊓ x ∈ P`.
    -- For each x: `Y.rel (a ⊓ x) (b ⊓ x)` (Y is a congruence). Saturation gives the iff.
    intro x
    exact hsat (Y.inf_congr hab (Y.refl x))

/-! ### Cor 4.12 (sublocale form) -/

/-- **Manuell Corollary 4.12** (sublocale form). A σ-sublocale `Y` is spatial
(i.e. `Y.Quotient` is a spatial σ-frame) iff `Y` equals the join (in our
sublocale order) of `clearCongr P` over prime σ-ideals `P` with `clearCongr P ≤ Y`. -/
theorem isSpatialσFrame_quotient_iff (Y : SigmaSublocale α) :
    IsSpatialσFrame Y.Quotient ↔
      Y = SigmaSublocale.sSup
        {Z : SigmaSublocale α | ∃ P : SigmaIdeal α,
          P.IsPrime ∧ clearCongr P ≤ Y ∧ Z = clearCongr P} := by
  rw [IsSpatialσFrame.iff_forall_prime_iff]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · -- Forward: spatial ⇒ Y = sSup.
    apply le_antisymm
    · -- `Y ≤ sSup`. Equivalent to `(sSup).rel ⊆ Y.rel`.
      intro a b hab
      -- `hab : (sSup ...).rel a b` = `∀ Z ∈ {…}, Z.rel a b`. Translate to primes of Y.Quotient.
      have hab' : ∀ P : SigmaIdeal α, P.IsPrime → clearCongr P ≤ Y →
          (clearCongr P).rel a b := by
        intro P hP hclear
        exact hab _ ⟨P, hP, hclear, rfl⟩
      -- For prime σ-ideals PQ of Y.Quotient: pullback gives a prime Y-saturated P.
      -- mkHom Y a = mkHom Y b iff condition on all primes of Y.Quotient.
      have key : ∀ PQ : SigmaIdeal Y.Quotient, PQ.IsPrime →
          (SigmaSublocale.Quotient.mk Y a ∈ PQ ↔ SigmaSublocale.Quotient.mk Y b ∈ PQ) := by
        intro PQ hPQ
        let P := (SigmaSublocale.Quotient.mkHom Y).idealPullback PQ
        have hP_prime : P.IsPrime := SigmaFrameHom.idealPullback_isPrime _ hPQ
        have hP_sat : SigmaIdeal.IsSaturatedBy P Y := idealPullback_isSaturated Y PQ
        have hclear : clearCongr P ≤ Y :=
          (clearCongr_le_iff_isSaturated Y P).mpr hP_sat
        have := hab' P hP_prime hclear
        rw [SigmaSublocale.clearCongr_rel_of_prime hP_prime] at this
        exact this
      -- Apply spatial ⇒ Y.rel a b.
      exact SigmaSublocale.Quotient.mk_eq_mk.mp (h _ _ key)
    · -- `sSup ≤ Y`: each `clearCongr P ≤ Y` in the indexing set.
      refine SigmaSublocale.sSup_le ?_
      rintro Z ⟨_, _, hclear, rfl⟩
      exact hclear
  · -- Reverse: Y = sSup ⇒ spatial.
    intro qa qb hcond
    -- Pick representatives.
    obtain ⟨a, rfl⟩ : ∃ a, SigmaSublocale.Quotient.mk Y a = qa := Quot.exists_rep qa
    obtain ⟨b, rfl⟩ : ∃ b, SigmaSublocale.Quotient.mk Y b = qb := Quot.exists_rep qb
    -- Translate the hypothesis through the prime correspondence.
    have habsSup : (SigmaSublocale.sSup
        {Z : SigmaSublocale α | ∃ P : SigmaIdeal α,
          P.IsPrime ∧ clearCongr P ≤ Y ∧ Z = clearCongr P}).rel a b := by
      rintro Z ⟨P, hP, hclear, rfl⟩
      rw [SigmaSublocale.clearCongr_rel_of_prime hP]
      -- Use the σ-ideal correspondence: P = pullback (pushforward P).
      have hP_sat : SigmaIdeal.IsSaturatedBy P Y :=
        (clearCongr_le_iff_isSaturated Y P).mp hclear
      let PQ := idealPushforward Y P
      have hPQ_prime : PQ.IsPrime := idealPushforward_isPrime Y hP hP_sat
      have hpull : (SigmaSublocale.Quotient.mkHom Y).idealPullback PQ = P :=
        idealPullback_idealPushforward Y hP_sat
      -- Apply hcond to `mk a, mk b` and the prime `PQ`.
      have := hcond PQ hPQ_prime
      change SigmaSublocale.Quotient.mkHom Y a ∈ PQ ↔ SigmaSublocale.Quotient.mkHom Y b ∈ PQ at this
      rw [show (a ∈ P) = (SigmaSublocale.Quotient.mkHom Y a ∈ PQ) from by
            rw [← hpull]; rfl,
          show (b ∈ P) = (SigmaSublocale.Quotient.mkHom Y b ∈ PQ) from by
            rw [← hpull]; rfl]
      exact this
    -- `Y.rel a b` (since Y = sSup, transport).
    have : Y.rel a b := h ▸ habsSup
    exact SigmaSublocale.Quotient.mk_eq_mk.mpr this
