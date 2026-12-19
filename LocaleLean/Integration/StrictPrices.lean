/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/

import LocaleLean.Integration.FiniteCoherence
import LocaleLean.Integration.NullPieces

/-! # Positive prices with unattained zero cover cost

Inside every nonempty null part of the random coin locale one can
price every nonempty clopen strictly positively and still cover the
whole part for arbitrarily little. Countably many announced covers
can simultaneously be given total cost at least one.
-/

open scoped ENNReal
namespace LocaleLean.Integration.ClopenPrice
open SigmaCompleteLattice
noncomputable section
variable {X : Type*} [SigmaFrame X]

private def weight (n : ℕ) := (2⁻¹ : ℝ≥0∞) ^ (n+1)
private theorem total : ∑' i, weight i = 1 := by
  simp_rw [weight, pow_succ]
  rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric_two, ENNReal.mul_inv_cancel]
    <;> norm_num

/-- A countable convex mixture, with positive weight at every index. -/
def mixture (q : ℕ → ClopenPrice X) : ClopenPrice X where
  pay A := ∑' i, weight i * (q i).pay A
  zero := by simp [ClopenPrice.zero]
  one := by simpa [ClopenPrice.one] using total
  split A B := by
    rw [← tsum_add]
    exact tsum_congr fun i => by rw [← mul_add, (q i).split]

def Strict (p : ClopenPrice X) : Prop := ∀ C, C.elt ≠ ⊥ → 0 < p.pay C

theorem strict_pass [Nontrivial X] (B : ℕ → Clopen X)
    (basis : ∀ A : X, A ≠ ⊥ → ∃ n, (B n).elt ≤ A ∧ (B n).elt ≠ ⊥)
    (D : ℕ → ℕ → Clopen X) (cov : ∀ i, σSup (fun j => (D i j).elt) = ⊤) :
    ∃ p : ClopenPrice X, p.Strict ∧ ∀ i, 1 ≤ ∑' j, p.pay (D i j) := by
  have step (n) : ∃ q : ClopenPrice X,
      ((B n).elt ≠ ⊥ → q.pay (B n) = 1) ∧ ∀ i, ∃ j, q.pay (D i j) = 1 := by
    by_cases h : (B n).elt = ⊥
    · obtain ⟨q, _, good⟩ := pass D cov
      exact ⟨q, fun ne => (ne h).elim, good⟩
    obtain ⟨q, _, one, good⟩ := pass_from (B n) h D cov
    exact ⟨q, fun _ => one, good⟩
  choose q chosen good using step
  refine ⟨mixture q, fun C ne => ?_, fun i => ?_⟩
  · obtain ⟨n, le, pos⟩ := basis C.elt ne
    refine lt_of_lt_of_le ?_ ((le_tsum (fun i => weight i * (q i).pay (B n)) n).trans
      ((mixture q).pay_mono (show B n ≤ C from le)))
    rw [chosen n pos, mul_one]
    exact pos_iff_ne_zero.mpr (pow_ne_zero _ (ENNReal.inv_ne_zero.mpr (by norm_num)))
  change 1 ≤ ∑' j, ∑' n, weight n * (q n).pay (D i j)
  rw [tsum_comm]
  refine total.ge.trans (tsum_le_tsum fun n => ?_)
  obtain ⟨j, hj⟩ := good n i
  have b := le_tsum (fun j => weight n * (q n).pay (D i j)) j
  rwa [hj, mul_one] at b

theorem Strict.cover_pos [Nontrivial X] {p : ClopenPrice X} (h : p.Strict)
    (C : ℕ → Clopen X) (cov : σSup (fun n => (C n).elt) = ⊤) :
    0 < ∑' n, p.pay (C n) := by
  have ne : ∃ n, (C n).elt ≠ ⊥ := by
    by_contra! bad
    simp_rw [bad, σSup_const] at cov
    exact bot_ne_top cov
  obtain ⟨i, hi⟩ := ne
  exact (h _ hi).trans_le (le_tsum (fun i => p.pay (C i)) i)

end
end LocaleLean.Integration.ClopenPrice

namespace CantorSpace.NullPieces
open LocaleLean.Integration SigmaCompleteLattice NoAlarm
noncomputable section

/-- No countable list of proposed covers is enough. Even with prices
positive on every nonempty relative clopen, the infimum is zero. -/
theorem unattained {Z : SigmaSublocale RandomOpens} (ne : Z ≠ ⊥)
    (null : randomValuation.outerSub Z = 0)
    (D : ℕ → ℕ → Clopen Z.Quotient) (cov : ∀ i, σSup (fun j => (D i j).elt) = ⊤) :
    ∃ p : ClopenPrice Z.Quotient, p.Strict ∧ (∀ i, 1 ≤ ∑' j, p.pay (D i j)) ∧
      p.CheapPartitions ∧ ∀ C : ℕ → Clopen Z.Quotient,
        σSup (fun n => (C n).elt) = ⊤ → 0 < ∑' n, p.pay (C n) := by
  have := ClopenPrice.nontrivial ne
  obtain ⟨B, basis⟩ := quotient_clopen_basis Z
  obtain ⟨p, pos, good⟩ := ClopenPrice.strict_pass B basis D cov
  exact ⟨p, pos, good, (ClopenPrice.null_iff _ random_fitted randomValuation_faithful
    random_clopen_cover Z).mp null p, pos.cover_pos⟩

end
end CantorSpace.NullPieces
