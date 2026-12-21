/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.RandomWalk
import LocaleLean.Measure.Polya

/-! # Pólya's theorem without points

Move `d` integer coordinates up or down by `d` fair coins at each step. On the
random space of tosses and positions, every region that the walk sends into
itself is null or everything exactly when `d ≤ 2` (`zero_one_iff`), and every
nonempty region of this kind is dense exactly when `d ≤ 2` (`minimal_iff`). For
`d ≥ 1` this space has no points (`no_points`).
-/

open TopologicalSpace MeasureTheory SigmaValuation SigmaSublocale SigmaCompleteLattice
open scoped ENNReal

namespace MarkovChain.Polya
noncomputable section

theorem walk_continuous {d : ℕ} (x : Lattice d) : Continuous fun a => walk a x :=
  continuous_of_discreteTopology

variable (d : ℕ)

/-- **Dimension two is the last one in which the walk leaves every open** of less
than full measure. -/
theorem exits_iff : Exits (ofMeasure (walkMeasure (coins d) (Lattice d)))
    (iterates (comapHom (chainMap walk_continuous))) ↔ d ≤ 2 :=
  (exits_iff_visits _ walk_continuous).trans (polya d)

/-- **The zero-one law holds exactly up to dimension two.** -/
theorem zero_one_iff : (∀ Z : SigmaSublocale (RandomChain (Lattice d) (coins d)),
    Stable (randomChain (coins d) walk_continuous) Z →
      (chainLaw (Lattice d) (coins d)).outerSub Z = 0 ∨ Z = ⊤) ↔ d ≤ 2 :=
  (zero_one_iff_visits _ walk_continuous).trans (polya d)

/-- **The random walk is minimal exactly up to dimension two.** -/
theorem minimal_iff : (∀ Z : SigmaSublocale (RandomChain (Lattice d) (coins d)),
    Stable (randomChain (coins d) walk_continuous) Z → Z ≠ ⊥ → IsDense Z) ↔ d ≤ 2 :=
  (minimal_iff_visits _ walk_continuous).trans (polya d)

theorem no_points [NeZero d] : IsEmpty (Point (RandomChain (Lattice d) (coins d))) := by
  have := samples_no_atoms (coins d) (r := 2⁻¹) (ENNReal.inv_lt_one.mpr ENNReal.one_lt_two)
    fun a => by
      rw [coins, smul_apply, Measure.count_singleton, smul_eq_mul, mul_one]
      exact ENNReal.inv_le_inv.mpr (le_self_pow₀ (by norm_num) (NeZero.ne d))
  exact randomChain_no_points (coins d)

/-- The walk to a random neighbour in the plane satisfies the exit condition. -/
theorem plane_exits : Exits (ofMeasure (walkMeasure (coins 2) (ℤ × ℤ)))
    (iterates (comapHom (chainMap (φ := planeStep) fun _ => continuous_of_discreteTopology))) :=
  (exits_iff_visits _ _).mpr plane_visits

end
end MarkovChain.Polya
