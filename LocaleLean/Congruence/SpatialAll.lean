/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LocaleLean.Congruence.SpatialSublocale

/-!
# Manuell Cor 4.13 — every σ-quotient spatial

Manuell's Cor 4.13 reads "𝔠L is spatial iff every quotient of L is spatial."
In our framework `CongruenceFrame α` is only a sub-σ-frame of
`(SigmaSublocale α)ᵒᵈ` (no direct `IsSpatialσFrame` hypothesis is built for it),
so we deliver the *right-hand side* in self-contained form:

  `(∀ Y : SigmaSublocale α, IsSpatialσFrame Y.Quotient) ↔
   (∀ Y, Y = sSup of clearCongr P with clearCongr P ≤ Y, P prime σ-ideal)`

This follows by applying the Cor 4.12 sublocale form
(`isSpatialσFrame_quotient_iff`) to every `Y`. Specializing to `Y = ⊤` (the
total congruence whose quotient is `α` itself) recovers Lemma 4.11 / spatial
of `α`.

## References

* Manuell, *Congruence frames of frames and κ-frames*, Cor 4.13.
-/

universe u

open SigmaSublocale

variable {α : Type u} [SigmaFrame α]

/-- The set of `clearCongr P`-σ-sublocales below a given `Y`, indexed by prime
σ-ideals. Used to package the Cor 4.13 statement. -/
def clearCongrPrimesBelow (Y : SigmaSublocale α) : Set (SigmaSublocale α) :=
  {Z | ∃ P : SigmaIdeal α, P.IsPrime ∧ clearCongr P ≤ Y ∧ Z = clearCongr P}

/-- **Manuell Corollary 4.13** (sublocale form). Every σ-quotient of `α` is a
spatial σ-frame iff every σ-sublocale of `α` is a join of `clearCongr P`s for
prime σ-ideals `P`. -/
theorem all_quotients_isSpatial_iff :
    (∀ Y : SigmaSublocale α, IsSpatialσFrame Y.Quotient) ↔
      (∀ Y : SigmaSublocale α, Y = SigmaSublocale.sSup (clearCongrPrimesBelow Y)) := by
  refine ⟨fun h Y => (isSpatialσFrame_quotient_iff Y).mp (h Y),
          fun h Y => (isSpatialσFrame_quotient_iff Y).mpr (h Y)⟩

/-- Specialization to `Y = ⊤` (the whole-space σ-sublocale; `⊤.Quotient ≅ α`):
`α` itself spatial iff `⊤ = sSup of clearCongr-of-primes`. This is Lemma 4.11
in our sublocale form (`isSpatialσFrame_iff_sSup_clearCongr_prime`); recorded
here as a sanity-check corollary of Cor 4.13's iff. -/
theorem all_quotients_isSpatial.spatial_self
    (h : ∀ Y : SigmaSublocale α, IsSpatialσFrame Y.Quotient) :
    IsSpatialσFrame α := by
  -- `⊤.Quotient ≅ α` so `IsSpatialσFrame ⊤.Quotient ↔ IsSpatialσFrame α`. We
  -- avoid building the iso explicitly and instead unfold via Lemma 4.11.
  have hTop := (isSpatialσFrame_quotient_iff (⊤ : SigmaSublocale α)).mp (h ⊤)
  rw [isSpatialσFrame_iff_sSup_clearCongr_prime]
  apply le_antisymm le_top
  -- `⊤ ≤ sSup {clearCongr P | P prime}` because every `clearCongr P` satisfies
  -- `clearCongr P ≤ ⊤`, so the indexing set in `clearCongrPrimesBelow ⊤` is the
  -- same (with the trivial `clearCongr P ≤ ⊤` constraint). Then transport `hTop`.
  conv_lhs => rw [hTop]
  refine SigmaSublocale.sSup_le ?_
  rintro Z ⟨P, hP, _, rfl⟩
  exact SigmaSublocale.le_sSup ⟨P, hP, rfl⟩
