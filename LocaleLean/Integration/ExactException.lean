/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/

import LocaleLean.Integration.NullSublocale

/-! # Which sublocales are exactly the infinite locus of a finite-cost game?

A countable intersection of open sublocales is a Gδ sublocale. Among
null sublocales these are precisely the exact infinite loci. For a
general null part the integrable game may also diverge elsewhere.
-/

open scoped LocaleIntegral ENNReal
open SigmaCompleteLattice SigmaValuation
open SigmaSublocale (openSub openSub_mono)
namespace SigmaSublocale
variable {X : Type*} [SigmaFrame X]

def IsGDelta (Z : SigmaSublocale X) : Prop :=
  ∃ U : ℕ → X, Z = SigmaSublocale.iInf (fun n => openSub (U n))

end SigmaSublocale

namespace LocaleLean.Integration.Conditioning
open LowerFunction
noncomputable section
variable {X : Type*} [SigmaFrame X] (μ : SigmaValuation X) {Z : SigmaSublocale X}

/-- Trim the infinite locus of an integrable lower function to the
prescribed countable intersection by truncating each stage. -/
theorem exact_infinite_iff :
    (∃ f : 𝓛₊ X, (∫ₗ f ∂μ) ≠ ⊤ ∧ infiniteLocus f = Z) ↔
      μ.outerSub Z = 0 ∧ Z.IsGDelta := by
  constructor
  · rintro ⟨f, hf, rfl⟩
    exact ⟨outerSub_infiniteLocus μ hf, ⟨fun n => f.above n, rfl⟩⟩
  rintro ⟨hz, U, e⟩
  obtain ⟨g, cost, sub⟩ := (null_iff_infinite μ).mp hz
  let D (n : ℕ) := (Finset.range (n+1)).inf U ⊓ g.above (↑(n+1 : ℕ))
  let s (n : ℕ) := LowerFunction.step (↑(n+1 : ℕ)) (D n)
  have le : supSeq s ≤ g := by
    apply supSeq_le
    intro n q
    unfold s
    rw [step_above]
    split
    next neg => rw [g.negative _ neg]
    split
    next lt => exact inf_le_right.trans (g.antitone lt.le)
    exact bot_le
  refine ⟨supSeq s, ne_top_of_le_ne_top cost (layerIntegral_mono μ le), le_antisymm ?_ ?_⟩
  · rw [e]
    apply SigmaSublocale.le_iInf
    intro n
    refine (SigmaSublocale.iInf_le _ n).trans (openSub_mono ?_)
    rw [supSeq_above]
    apply σSup_le
    intro j
    unfold s
    rw [step_above, ite_eq_right (not_lt.mpr (Nat.cast_nonneg n))]
    split
    next h =>
      have hn : n < j+1 := by exact_mod_cast h
      exact inf_le_left.trans (Finset.inf_le (Finset.mem_range.mpr hn))
    exact bot_le
  apply SigmaSublocale.le_iInf
  intro n
  have cover : Z ≤ openSub (D n) := by
    unfold D
    rw [SigmaSublocale.openSub_inf]
    refine le_inf ?_ (sub.trans (SigmaSublocale.iInf_le _ (n+1)))
    suffices a : ∀ t : Finset ℕ, Z ≤ openSub (t.inf U) from a _
    intro t
    induction t using Finset.induction_on with
    | empty => simp [SigmaSublocale.openSub_top]
    | insert j t h ih =>
      rw [Finset.inf_insert, SigmaSublocale.openSub_inf]
      exact le_inf (e.le.trans (SigmaSublocale.iInf_le _ j)) ih
  refine cover.trans (openSub_mono (le_trans ?_ (le_supSeq s n _)))
  simp [s, step_above, not_lt.mpr (Nat.cast_nonneg n : (0 : ℚ) ≤ n)]

end
end LocaleLean.Integration.Conditioning
