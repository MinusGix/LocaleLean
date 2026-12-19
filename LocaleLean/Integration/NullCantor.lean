/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.UnboundedSections
import LocaleLean.Congruence.Dense

/-! # The infinite locus of a mean-one payoff

A countable join of closed patches detects equality of all opens.
A nonempty dense null sublocale can still miss every such patch.
-/

open scoped LocaleIntegral ENNReal
open SigmaSublocale LocaleLean.Integration
namespace CantorSpace.RareBlocks
noncomputable section

theorem dense_infinite : IsDense (infiniteLocus average) := by
  apply IsDense.mono _ densestSub_isDense
  apply SigmaSublocale.le_iInf
  intro n
  apply le_densestSub
  intro a ha
  change ⊥ ⊓ average.above n = a ⊓ average.above n at ha
  rw [bot_inf_eq, inf_comm a] at ha
  exact dense_tail n a ha.symm

/-- A countable join of closed patches is top, yet a nonempty dense
null sublocale misses each of them. -/
theorem missed_by_cover :
    SigmaSublocale.iSup (boundedPatch average) = ⊤ ∧
    infiniteLocus average ≠ ⊥ ∧
    randomValuation.outerSub (infiniteLocus average) = 0 ∧
    ∀ n, infiniteLocus average ⊓ boundedPatch average n = ⊥ := by
  have fin : (∫ₗ average ∂randomValuation) ≠ ⊤ := by rw [average_integral]; simp
  refine ⟨boundedPatch_cover _ randomValuation_faithful fin, ?_,
    outerSub_infiniteLocus _ fin, fun n => ?_⟩
  · intro e
    have h := dense_infinite
    rw [e] at h
    exact top_ne_bot (h ⊤ trivial)
  · apply bot_unique
    exact (inf_le_inf_right _ (SigmaSublocale.iInf_le
      (fun i => openSub (average.above i)) n)).trans (openSub_inf_closedSub_eq_bot _).le

end
end CantorSpace.RareBlocks
