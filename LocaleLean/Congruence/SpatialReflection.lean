/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LocaleLean.Congruence.SpatialAll

/-!
# Manuell §4.1 — Spatial reflection `σ` of a σ-sublocale

Manuell's spatial reflection `σ : 𝔠L → 𝔠L` sends a congruence `C` to the
smallest spatial congruence `≥ C`. In our sublocale order this becomes the
*largest* spatial σ-sublocale `≤ C`, given explicitly by

  `σ C := sSup {clearCongr P | P prime σ-ideal of α ∧ clearCongr P ≤ C}`
       =  `sSup (clearCongrPrimesBelow C)`.

This is a reflective coreflection in the order-theoretic sense: `σ` is
extensive ↓ (`σ C ≤ C`), monotone, idempotent, and `σ C` is always spatial
(its quotient is a spatial σ-frame).

## Universal property

`σ C` is the largest spatial σ-sublocale `≤ C`: for any `Y ≤ C` with
`IsSpatialσFrame Y.Quotient`, we have `Y ≤ σ C`. Equivalently, the
inclusion of spatial σ-sublocales into `SigmaSublocale α` has `σ` as a
right adjoint (in the order-theoretic sense).

## Connection to Manuell Theorem 4.15

Manuell's Thm 4.15 asserts `ΩΣ(L/C) ≅ L/σ(C)`: the spatial reflection of
the σ-frame quotient `L/C` (as a σ-frame) coincides with the quotient by
`σ C`. With the present file we have:

* `(spatialReflection C).Quotient` is spatial.
* It receives a surjective σ-frame hom from `C.Quotient` (from `C ≥ σ C`
  in our order, i.e. `σ C ≤ C`).
* It is universal: any spatial quotient of `C.Quotient` factors through it.

Promoting these into a stated isomorphism `KSpace.Opens (Sigma.toKSpace
C.Quotient) ≅ (spatialReflection C).Quotient` requires the `KSpace.Opens`
spatial-reflection identification (i.e. `ΩΣF` is the spatial reflection
of `F`) on top of what we have. Recorded in `ROADMAP.md` as the next
follow-up; the σ-frame-side universal property is fully captured here.

## References

* Manuell, *Congruence frames of frames and κ-frames*, §4.1, Thm 4.15.
-/

universe u

open SigmaSublocale

variable {α : Type u} [SigmaFrame α]

namespace SigmaSublocale

/-! ### Definition and basic facts -/

/-- The **spatial reflection** of a σ-sublocale `C`: the largest spatial
σ-sublocale `≤ C` (in our order; in Manuell's congruence order this is the
smallest spatial congruence `≥ C`). -/
def spatialReflection (C : SigmaSublocale α) : SigmaSublocale α :=
  SigmaSublocale.sSup (clearCongrPrimesBelow C)

@[inherit_doc] notation "σ" => spatialReflection

/-- `σ C ≤ C`: the spatial reflection refines `C`. -/
theorem spatialReflection_le (C : SigmaSublocale α) : spatialReflection C ≤ C := by
  refine SigmaSublocale.sSup_le ?_
  rintro Z ⟨_, _, hclear, rfl⟩
  exact hclear

/-- `σ` is monotone: if `C ≤ D`, then `σ C ≤ σ D`. -/
theorem spatialReflection_mono {C D : SigmaSublocale α} (hCD : C ≤ D) :
    spatialReflection C ≤ spatialReflection D := by
  refine SigmaSublocale.sSup_le ?_
  rintro Z ⟨P, hP, hclear, rfl⟩
  -- `clearCongr P ≤ C ≤ D`, so it lies in `clearCongrPrimesBelow D`.
  exact SigmaSublocale.le_sSup ⟨P, hP, hclear.trans hCD, rfl⟩

/-! ### Spatiality of `σ C`

Key fact: `clearCongrPrimesBelow (σ C) = clearCongrPrimesBelow C`, hence
`σ C` is its own sSup-of-clearCongr-primes, which by Cor 4.12 means its
quotient is spatial. -/

private theorem clearCongrPrimesBelow_spatialReflection (C : SigmaSublocale α) :
    clearCongrPrimesBelow (spatialReflection C) = clearCongrPrimesBelow C := by
  ext Z
  refine ⟨fun ⟨P, hP, hclear, hZ⟩ => ⟨P, hP, hclear.trans (spatialReflection_le C), hZ⟩,
          fun ⟨P, hP, hclear, hZ⟩ => ⟨P, hP, ?_, hZ⟩⟩
  -- `clearCongr P ∈ clearCongrPrimesBelow C` ⇒ `clearCongr P ≤ σ C`.
  exact SigmaSublocale.le_sSup ⟨P, hP, hclear, rfl⟩

/-- `σ C` is its own spatial reflection: `σ (σ C) = σ C` (idempotency). -/
theorem spatialReflection_idempotent (C : SigmaSublocale α) :
    spatialReflection (spatialReflection C) = spatialReflection C :=
  congrArg SigmaSublocale.sSup (clearCongrPrimesBelow_spatialReflection C)

/-- **Spatiality of `σ C`.** `(σ C).Quotient` is a spatial σ-frame. -/
theorem isSpatialσFrame_spatialReflection_quotient (C : SigmaSublocale α) :
    IsSpatialσFrame (spatialReflection C).Quotient := by
  rw [isSpatialσFrame_quotient_iff]
  -- Refold the inline set comprehension as `clearCongrPrimesBelow`, then rewrite.
  change spatialReflection C =
    SigmaSublocale.sSup (clearCongrPrimesBelow (spatialReflection C))
  rw [clearCongrPrimesBelow_spatialReflection]
  rfl

/-! ### Universal property -/

/-- **Universal property of the spatial reflection.** For any spatial
σ-sublocale `Y ≤ C`, we have `Y ≤ σ C`. Equivalently, `σ C` is the largest
spatial σ-sublocale below `C` in our order. -/
theorem le_spatialReflection_of_isSpatial {C Y : SigmaSublocale α}
    (hYC : Y ≤ C) (hYsp : IsSpatialσFrame Y.Quotient) :
    Y ≤ spatialReflection C := by
  -- Rewrite `Y` as its own sSup of clearCongr-primes (Cor 4.12).
  rw [(isSpatialσFrame_quotient_iff Y).mp hYsp]
  refine SigmaSublocale.sSup_le ?_
  rintro Z ⟨P, hP, hclearY, rfl⟩
  -- `clearCongr P ≤ Y ≤ C`, so `clearCongr P ∈ clearCongrPrimesBelow C`.
  exact SigmaSublocale.le_sSup ⟨P, hP, hclearY.trans hYC, rfl⟩

/-- Greatest-spatial characterization: `σ C` is the unique largest spatial
σ-sublocale `Y ≤ C`. -/
theorem spatialReflection_eq_iSup_spatial (C : SigmaSublocale α) :
    spatialReflection C =
      SigmaSublocale.sSup
        {Y : SigmaSublocale α | Y ≤ C ∧ IsSpatialσFrame Y.Quotient} := by
  apply le_antisymm
  · -- `σ C ≤ sSup …` because `σ C` itself is spatial and `≤ C`.
    refine SigmaSublocale.le_sSup ?_
    exact ⟨spatialReflection_le C, isSpatialσFrame_spatialReflection_quotient C⟩
  · -- `sSup … ≤ σ C` by the universal property at each `Y`.
    refine SigmaSublocale.sSup_le ?_
    rintro Y ⟨hYC, hYsp⟩
    exact le_spatialReflection_of_isSpatial hYC hYsp

/-! ### Spatial fixed points

`σ` is a closure-like operator (extensive ↓, monotone, idempotent). Its
fixed points are exactly the spatial σ-sublocales. -/

theorem isSpatialσFrame_quotient_iff_spatialReflection_eq (C : SigmaSublocale α) :
    IsSpatialσFrame C.Quotient ↔ spatialReflection C = C :=
  ⟨fun h => ((isSpatialσFrame_quotient_iff C).mp h).symm,
   fun h => h ▸ isSpatialσFrame_spatialReflection_quotient C⟩

end SigmaSublocale
