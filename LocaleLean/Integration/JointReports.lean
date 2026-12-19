/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/

import LocaleLean.Integration.JointCoins
import LocaleLean.Integration.ConditionalLaw

/-! # Conditional prices reveal the coupling

The space of full reports about the first coordinate is the same under
copying and independence. The conditional price of a second-coordinate
ticket distinguishes the two experiments.
-/

open SigmaFrame SigmaFrame.Tensor SigmaCompleteLattice SigmaValuation
open scoped LocaleIntegral ENNReal
namespace CantorSpace.Joint
open LocaleLean.Integration Conditioning
noncomputable section

/-- Observe the first stream of the independent pair. -/
def observeIndependent : Experiment randomValuation independent where
  reports := coinReports
  generates := coinReports_generate
  observe := inl
  marginal U := (marginals U).1

/-- Observe the first stream of the copied pair. -/
def observeCopied : Experiment randomValuation copied where
  reports := coinReports
  generates := coinReports_generate
  observe := inl
  marginal U := (marginals U).2.2.1

/-- Under independence the price of a second-stream ticket is constant. -/
theorem independent_price (V : RandomOpens) :
    observeIndependent.density (inr V) =
      (randomValuation V).toReal • SignedLayer.event randomValuation ⊤ := by
  apply SignedLayer.ext
  intro U
  rw [Experiment.density_on, SignedLayer.integralOn_smul, SignedLayer.integralOn_event, top_inf_eq,
    inf_comm]
  change (independent (tmul U V)).toReal = _
  rw [independent_rectangle, ENNReal.toReal_mul, mul_comm]

/-- Under copying the same ticket has the price of a first-stream indicator. -/
theorem copied_price (V : RandomOpens) :
    observeCopied.density (inr V) = SignedLayer.event randomValuation V := by
  apply SignedLayer.ext
  intro U
  rw [Experiment.density_on, SignedLayer.integralOn_event, inf_comm]
  change (copied (tmul U V)).toReal = _
  rw [copied_rectangle, inf_comm]

/-- Any ticket with a price strictly between zero and one distinguishes the couplings. -/
theorem different_prices (V : RandomOpens) (pos : 0 < (randomValuation V).toReal)
    (lt : (randomValuation V).toReal < 1) :
    observeIndependent.density (inr V) ≠ observeCopied.density (inr V) := by
  rw [independent_price, copied_price]
  intro e
  have h := congrArg (fun p : L¹ₗ randomValuation => p.integralOn V) e
  rw [SignedLayer.integralOn_smul, SignedLayer.integralOn_event, SignedLayer.integralOn_event,
    top_inf_eq, inf_idem] at h
  exact (ne_of_lt (mul_lt_of_lt_one_left pos lt)) h

/-- The report isomorphism fixes the original tests and preserves prices of opens
in the first-coordinate report space. -/
theorem same_reports :
    let f := NoAlarm.random_fitted
    ∃ (k : observeIndependent.Reports f →σ observeCopied.Reports f)
      (l : observeCopied.Reports f →σ observeIndependent.Reports f),
      (∀ U, k (base f observeIndependent.density U) = base f observeCopied.density U) ∧
      (∀ A, law f observeCopied.density (k A) = law f observeIndependent.density A) ∧
      l.comp k = SigmaFrameHom.id ∧ k.comp l = SigmaFrameHom.id :=
  observeIndependent.reports_iso NoAlarm.random_fitted observeCopied

end
end CantorSpace.Joint
