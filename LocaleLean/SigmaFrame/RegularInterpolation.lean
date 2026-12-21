/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.SigmaFrame.Normal
import LocaleLean.Regularity

/-! # Regular σ-frames are fitted

Use the countable approximations by elements rather below a given
element. Normality and interpolation are in `SigmaFrame.Normal`.
-/

namespace IsRegularσFrame
variable {X : Type*} [SigmaFrame X] [IsRegularσFrame X]

open SigmaSublocale in
theorem fitted : IsFitted X := by
  apply isFitted_of_closedSub_eq_sInf
  intro a
  refine le_antisymm (SigmaSublocale.le_sInf ?_) ?_
  · rintro _ ⟨_, h, rfl⟩
    exact h
  obtain ⟨f, hf, eq⟩ := exists_rather_below a
  suffices ∀ i, SigmaSublocale.sInf {W | ∃ U, closedSub a ≤ openSub U ∧ W = openSub U}
      ≤ closedSub (f i) by
    exact (le_closedSub_σSup f _ this).trans (closedSub_anti eq.le)
  intro i
  obtain ⟨c, dis, full⟩ := hf i
  refine le_trans (b := openSub c) (SigmaSublocale.sInf_le
    ⟨c, closedSub_le_openSub_iff.mpr ((sup_comm _ _).trans full), rfl⟩) ?_
  exact fun _ _ => closedSub_rel_implies_openSub_rel dis

end IsRegularσFrame
