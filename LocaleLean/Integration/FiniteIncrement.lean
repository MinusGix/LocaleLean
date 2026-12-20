/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Measure.SigmaValuation

/-! # The valuation above an element of finite price

Neither the overall price nor any ambient σ-frame law is needed.
The distributive law at the element used as a cut suffices.
-/

open scoped ENNReal
open SigmaCompleteLattice
noncomputable section
namespace SigmaValuation
variable {X : Type*} [SigmaCompleteLattice X] (μ : SigmaValuation X) (U : X)

/-- The increment relative to U. -/
def increment (fin : μ U ≠ ∞)
    (dist : ∀ a b, U ⊔ (a ⊓ b) = (U ⊔ a) ⊓ (U ⊔ b)) : SigmaValuation X where
  toFun V := μ (U ⊔ V) - μ U
  map_bot' := by simp
  monotone' _ _ h := tsub_le_tsub_right (μ.mono (sup_le_sup_left h U)) _
  modular' V W := by
    have cancel (A B : X) :
        (μ (U ⊔ A) - μ U + (μ (U ⊔ B) - μ U)) + (μ U + μ U) =
          μ (U ⊔ A) + μ (U ⊔ B) := by
      rw [add_add_add_comm, tsub_add_cancel_of_le (μ.mono le_sup_left),
        tsub_add_cancel_of_le (μ.mono le_sup_left)]
    apply (ENNReal.add_left_inj (ENNReal.add_ne_top.mpr
      ⟨fin, fin⟩)).mp
    rw [cancel, cancel, μ.modular, ← dist, sup_sup_sup_comm, sup_idem]
  σcontinuous' f hf := by
    have h : Monotone (fun n => U ⊔ f n) := fun _ _ e => sup_le_sup_left (hf e) U
    rw [sup_σSup_eq, μ.σcontinuous h, ENNReal.iSup_sub]

theorem increment_add (fin : μ U ≠ ∞)
    (dist : ∀ a b, U ⊔ (a ⊓ b) = (U ⊔ a) ⊓ (U ⊔ b)) (V : X) :
    μ.increment U fin dist V + μ (U ⊓ V) = μ V := by
  change μ (U ⊔ V) - μ U + μ (U ⊓ V) = μ V
  apply (ENNReal.add_right_inj (fin)).mp
  rw [← add_assoc, add_tsub_cancel_of_le (μ.mono le_sup_left), ← μ.modular]

end SigmaValuation
end
