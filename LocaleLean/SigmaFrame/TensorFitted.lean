/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Fitted
import LocaleLean.PullbackSublocale
import LocaleLean.SigmaFrame.TensorCover

/-! # Products of fitted σ-frames are fitted

The complement of a rectangle is the union of two closed sublocales, one from each factor.
Each is a meet of opens, and the coframe law combines the two meets.
-/

open SigmaCompleteLattice SigmaSublocale SigmaFrame.Tensor
open scoped SigmaFrame
universe u

namespace SigmaFrame.Tensor
variable {X Y : Type u} [SigmaFrame X] [SigmaFrame Y] [DecidableEq X] [DecidableEq Y]

theorem isFitted (fx : IsFitted X) (fy : IsFitted Y) : IsFitted (X ⊗σ Y) := by
  refine isFitted_of_closedSub_eq_sInf fun W => ?_
  refine le_antisymm (SigmaSublocale.le_sInf ?_) ?_
  · rintro _ ⟨U, h, rfl⟩
    exact h
  obtain ⟨a, b, rfl⟩ := exists_rectangles W
  refine le_closedSub_σSup _ _ fun i => ?_
  have e : closedSub (tmul (a i) (b i)) =
      pullback inl (closedSub (a i)) ⊔ pullback inr (closedSub (b i)) := by
    rw [pullback_closedSub, pullback_closedSub, tmul_def, closedSub_inf]
  rw [e, pullback_eq_sInf_openSub_of_fitted fy, sup_sInf]
  refine SigmaSublocale.le_sInf ?_
  rintro _ ⟨_, ⟨V, hV, rfl⟩, rfl⟩
  change _ ≤ pullback inl (closedSub (a i)) ⊔ openSub (inr V)
  rw [sup_comm, pullback_eq_sInf_openSub_of_fitted fx, sup_sInf]
  refine SigmaSublocale.le_sInf ?_
  rintro _ ⟨_, ⟨U, hU, rfl⟩, rfl⟩
  change _ ≤ openSub (inr V) ⊔ openSub (inl U)
  rw [← openSub_sup]
  refine SigmaSublocale.sInf_le ⟨_, (closedSub_σSup_le _ i).trans ?_, rfl⟩
  rw [e, openSub_sup, sup_comm, ← pullback_openSub, ← pullback_openSub]
  exact sup_le_sup (pullback_mono _ hV) (pullback_mono _ hU)

end SigmaFrame.Tensor
