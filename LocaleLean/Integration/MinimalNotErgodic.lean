/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.TwoErgodicLaws
import LocaleLean.Integration.BiasSeparation
import LocaleLean.Integration.BilateralShift
import LocaleLean.Measure.BernoulliShift
import LocaleLean.Measure.ErgodicExit

/-! # A minimal map that is not ergodic

Take two coins of different bias strictly between zero and one, and the
random sequences that belong to either. The shift preserves both laws and is
ergodic for each. On the joint random space, which has a faithful measure,
every nonempty region that the shift sends into itself is dense, and yet the
zero-one law fails. The sequences random for one of the two coins form a
stable region that carries exactly half of the measure.
-/

open MeasureTheory TopologicalSpace
open SigmaSublocale SigmaCompleteLattice SigmaValuation
open scoped ENNReal
namespace CantorSpace.Frequency
noncomputable section
open Random Random.CommonSupport NullPieces.Coordinates

theorem translate_iterate (z : ℤ) (k : ℕ) (i : ℕ) :
    (translate z)^[k] i = index (index.symm i + k * z) := by
  induction k with
  | zero => rw [Nat.cast_zero, zero_mul, add_zero, index.apply_symm_apply]; rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, translate_index, Nat.cast_succ, add_mul, one_mul,
      add_assoc]

/-- A nonzero shift is ergodic for every coin. -/
theorem ergodic_shift (m : Measure Bool) [IsProbabilityMeasure m] {z : ℤ} (nz : z ≠ 0) :
    Ergodic (read (translate z)) (streams m) := by
  refine BernoulliShift.ergodic_reindex m (translate z).injective fun i a b h => ?_
  simp only [translate_iterate] at h
  exact_mod_cast mul_right_cancel₀ nz (add_left_cancel (index.injective h))

/-- The shift on opens. -/
def shiftOpens (z : ℤ) : Streams →σ Streams := comapHom (read (translate z))

theorem shift_mass (m : Measure Bool) [IsProbabilityMeasure m] {z : ℤ} (nz : z ≠ 0)
    (U : Streams) : law m (shiftOpens z U) = law m U :=
  (ergodic_shift m nz).toMeasurePreserving.measure_preimage
    U.isOpen.measurableSet.nullMeasurableSet

/-- **The zero-one law for a biased coin**, for all sublocales. -/
theorem coin_zero_one (m : Measure Bool) [IsProbabilityMeasure m] {z : ℤ} (nz : z ≠ 0) :
    ZeroOne (law m) (shiftOpens z) := by
  intro Z st
  have h := (ergodic_iff (streams m) opens_isFitted
    (ergodic_shift m nz).toMeasurePreserving).mp (ergodic_shift m nz) Z st
  rwa [aeSub_eq_ran _ opens_isFitted] at h

variable {p q : InteriorBias}

theorem same_null (u : Streams) : law (toss p) u = 0 ↔ law (toss q) u = 0 := by
  constructor <;> intro h
  · rw [full_support _ (toss_support p) u h, SigmaValuation.map_bot]
  · rw [full_support _ (toss_support q) u h, SigmaValuation.map_bot]

theorem randomFor_ne (ne : p ≠ q) : ran (law (toss p)) ≠ ran (law (toss q)) := by
  intro e
  refine exceptBias_ne q (bot_unique ?_)
  rw [← exceptBias_misses q]
  exact le_inf le_rfl ((exceptBias_le ne).trans e.le)

variable (p q) in
/-- Sequences that are random for one of the two coins. -/
abbrev EitherCoin := Joint (law (toss p)) (law (toss q))

variable (p q) in
/-- The average of the two laws, up to a factor of two. -/
abbrev eitherLaw : SigmaValuation (EitherCoin p q) :=
  jointLaw (law (toss p)) (law (toss q)) opens_isFitted

/-- The shift on the joint space. -/
abbrev eitherShift {z : ℤ} (nz : z ≠ 0) : EitherCoin p q →σ EitherCoin p q :=
  jointMap opens_isFitted (shift_mass (toss p) nz) (shift_mass (toss q) nz)

/-- **Minimal but not ergodic.** The law is faithful and the shift preserves it.
Every nonempty region that the shift sends into itself is dense. Still, some such
region has mass one out of two. -/
theorem minimal_not_ergodic (ne : p ≠ q) {z : ℤ} (nz : z ≠ 0) :
    IsFaithful (eitherLaw p q) ∧
    (∀ u, eitherLaw p q (eitherShift nz u) = eitherLaw p q u) ∧
    (∀ Z, Z ≤ pullback (eitherShift (p := p) (q := q) nz) Z → Z ≠ ⊥ → IsDense Z) ∧
    eitherLaw p q ⊤ = 2 ∧
    ∃ Z, Z ≤ pullback (eitherShift (p := p) (q := q) nz) Z ∧ (eitherLaw p q).outerSub Z = 1 := by
  have fit := opens_isFitted
  have pp := shift_mass (toss p) nz
  have pq := shift_mass (toss q) nz
  have zp := coin_zero_one (toss p) nz
  have zq := coin_zero_one (toss q) nz
  refine ⟨joint_faithful fit, joint_preserving fit pp pq,
    fun Z st => joint_dense fit pp pq zp zq same_null st, ?_,
    _, first_stable fit pp pq, ?_⟩
  · change law (toss p) ⊤ + law (toss q) ⊤ = 2
    rw [IsProbabilityValuation.measure_top, IsProbabilityValuation.measure_top, one_add_one_eq_two]
  · rw [first_mass fit pp pq zp zq (randomFor_ne ne), IsProbabilityValuation.measure_top]

/-- Every region that the shift sends into itself is null, everything, or contains
the random part of exactly one coin and has mass one. -/
theorem either_cases {z : ℤ} (nz : z ≠ 0) {Z : SigmaSublocale (EitherCoin p q)}
    (st : Z ≤ pullback (eitherShift nz) Z) :
    (eitherLaw p q).outerSub Z = 0 ∨ (eitherLaw p q).outerSub Z = 1 ∨ Z = ⊤ := by
  have h := joint_cases opens_isFitted (shift_mass (toss p) nz) (shift_mass (toss q) nz)
    (coin_zero_one (toss p) nz) (coin_zero_one (toss q) nz) st
  rw [IsProbabilityValuation.measure_top, IsProbabilityValuation.measure_top] at h
  tauto

end
end CantorSpace.Frequency
