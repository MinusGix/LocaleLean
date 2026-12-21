/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.SigmaFrame.Regular
import Mathlib.Data.Fintype.Order

/-! # A failed meet rule for the completely below relation -/

namespace CompletelyBelow

/-- The three-element chain already refutes the proposed lemma. -/
theorem not_meet_rule_fin_three :
    ¬ (∀ a b c : Fin 3, CompletelyBelow a c → CompletelyBelow b c →
      CompletelyBelow (a ⊓ b) (a ⊓ c)) := by
  intro rule
  have no : ¬ IsComplementedElem (1 : Fin 3) := by
    unfold IsComplementedElem
    decide
  exact no (meet_rule_forces_complements rule 1)

end CompletelyBelow
