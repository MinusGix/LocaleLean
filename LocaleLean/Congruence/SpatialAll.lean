/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LocaleLean.Congruence.SpatialSublocale
import LocaleLean.Congruence.Lemma49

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

/-! ### Manuell Cor 4.13 (`𝔠L` form) — partial direction

Manuell's Cor 4.13 states "`𝔠L` is spatial iff every quotient of `L` is
spatial." We deliver the easy direction `IsSpatialσFrame 𝔠L → IsSpatialσFrame α`
(specialized to `Y = ⊤`); the corresponding "every quotient spatial" statement
is in `all_quotients_isSpatial_iff` above.

The forward direction `IsSpatialσFrame 𝔠L → ∀ Y, IsSpatialσFrame Y.Quotient`
for general `Y` requires showing that spatial `𝔠L` implies spatial of the
σ-frame quotient `𝔠L / congToIdeal Y`, which is not automatic from spatiality
of the source. The converse `(∀ Y, IsSpatialσFrame Y.Quotient) → IsSpatialσFrame 𝔠L`
needs an "every σ-ideal of `𝔠L` is `sInf` of primes" extension of
`IsSpatialσFrame.iff_forall_prime_iff` to non-principal ideals (a Krull-type
result for σ-frames). Both deferred. -/

/-- **Manuell Cor 4.13 (easy direction).** If `𝔠L` is spatial as a σ-frame,
then `α` is spatial as a σ-frame.

Proof: take `a, b ∈ α` with the same prime-σ-ideal-of-α membership; want
`a = b`. Apply spatial `𝔠L` to `(∇a, ∇b)`: each prime σ-ideal `J` of `𝔠L`
arises (Lemma 4.9) as `congToIdeal (clearCongr Q)` for some prime σ-ideal `Q`
of `α`, with `∇x ∈ J ↔ x ∈ Q` (via `congToIdeal_clearCongr_eq_generalizedClosedStar`
+ `mem_generalizedClosedStar_kernel_iff` + `clearHom_nabla`). The hypothesis
gives the iff for each `Q`, hence `∇a = ∇b` and (by `nabla_injective`)
`a = b`. -/
theorem isSpatialσFrame_of_isSpatialσFrame_congruenceFrame [DecidableEq α]
    (hcL : IsSpatialσFrame (CongruenceFrame α)) :
    IsSpatialσFrame α := by
  classical
  rw [IsSpatialσFrame.iff_forall_prime_iff]
  intro a b hprime
  -- Spatial 𝔠L in iff_forall_prime_iff form.
  rw [IsSpatialσFrame.iff_forall_prime_iff] at hcL
  -- ∇ injective; suffice ∇a = ∇b.
  apply CongruenceFrame.nabla_injective
  apply hcL
  intro J hJ
  -- J prime σ-ideal of 𝔠L corresponds (Lemma 4.9 + Madden) to a prime σ-ideal Q of α.
  have hMP : SigmaSublocale.IsManuellPrime (CongruenceFrame.idealToCong J) :=
    (CongruenceFrame.isPrime_iff_isManuellPrime_idealToCong J).mp hJ
  obtain ⟨Q, hQ, hCQ⟩ := CongruenceFrame.clearCongr_of_isManuellPrime hMP
  have hJeq : J = CongruenceFrame.congToIdeal (clearCongr Q) := by
    rw [← hCQ, CongruenceFrame.congToIdeal_idealToCong]
  -- Bridge: ∇x ∈ congToIdeal (clearCongr Q) ↔ x ∈ Q.
  have bridge : ∀ x, CongruenceFrame.nabla x ∈
      CongruenceFrame.congToIdeal (clearCongr Q) ↔ x ∈ Q := by
    intro x
    rw [CongruenceFrame.congToIdeal_clearCongr_eq_generalizedClosedStar hQ,
        CongruenceFrame.mem_generalizedClosedStar_kernel_iff,
        CongruenceFrame.clearHom_nabla]
    -- Goal: (x ∉ Q) = ⊥ ↔ x ∈ Q. In Prop, ⊥ = False.
    change ((x ∉ Q) = False) ↔ x ∈ Q
    refine ⟨fun h => ?_, fun h => ?_⟩
    · by_contra hx; exact (h ▸ hx : False)
    · exact propext ⟨fun hx => hx h, False.elim⟩
  rw [hJeq, bridge a, bridge b]
  exact hprime Q hQ
