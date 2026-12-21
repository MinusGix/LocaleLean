/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.NullEnvelope
import LocaleLean.SigmaSublocale.ComplementedSelection

/-! # Reconstruction with a complemented random sublocale

For finite fitted laws, a complement of Ran is null. Selection on Ran
then suffices for the trace theorem. With local null envelopes and null
complements of full opens, the converse is intrinsic to the piece order.
-/

namespace SigmaValuation
open SigmaSublocale Order BoundedJoinIdeal Random
variable {X : Type*} [SigmaFrame X] (μ : SigmaValuation X)
  [IsFiniteValuation μ] (fit : IsFitted X)

/-- Selection is needed only on Ran. No envelope hypothesis is required. -/
noncomputable def randomComplementInterval (comp : IsComplemented (ran μ)) :
    Set.Iic (SupSet.sSup μ.nullPieces) ≃o BoundedJoinIdeal μ.nullPieces :=
  intervalIsoOfComplement μ.nullPieces_lower μ.nullPieces_closed comp.choose_spec
    (μ.null_of_compl_ran fit comp.choose_spec) (comapOrderIso (ran μ))
      (quotientValuation_faithful μ fit).generated

theorem randomComplementInterval_apply (comp : IsComplemented (ran μ))
    (A : Set.Iic (SupSet.sSup μ.nullPieces)) :
    μ.randomComplementInterval fit comp A = trace μ.nullPieces_lower A.val := rfl

include fit in
theorem countableMeets_of_ran_complemented (comp : IsComplemented (ran μ)) :
    CountableMeetsAt (⊥ : BoundedJoinIdeal μ.nullPieces) :=
  countableMeets_bot.map_bot ((comapOrderIso _).trans (μ.randomComplementInterval fit comp))

variable (env : μ.LocalNullEnvelope) (full : ∀ U, μ U = μ ⊤ → ∃ V, μ V = 0 ∧ IsCompl U V)
include fit full

theorem ran_complemented_of_greatest (h : μ.HasGreatestNullOpen) :
    IsComplemented (ran μ) := by
  obtain ⟨U, eq⟩ := μ.ran_closed_of_greatestNullOpen fit full h
  exact eq.symm ▸ (show IsComplemented (closedSub U) from ⟨_, closedSub_isCompl_openSub U⟩)

include env

/-- Countable reduction at bottom of the completion is equivalent to
the existence of the greatest null open in this class. -/
theorem completion_lindelof_iff :
    CountableMeetsAt (⊥ : BoundedJoinIdeal μ.nullPieces) ↔ μ.HasGreatestNullOpen :=
  ⟨μ.greatestNullOpen_of_countableMeets env, fun h =>
    μ.countableMeets_of_ran_complemented fit (μ.ran_complemented_of_greatest fit full h)⟩

theorem completion_complemented_iff :
    CountableMeetsAt (⊥ : BoundedJoinIdeal μ.nullPieces) ↔ IsComplemented (ran μ) :=
  ⟨fun h => μ.ran_complemented_of_greatest fit full (μ.greatestNullOpen_of_countableMeets env h),
    μ.countableMeets_of_ran_complemented fit⟩

/-- When the intrinsic test passes, the canonical trace supplies the
representation. When it fails, even an abstract isomorphism is impossible. -/
theorem completion_interval_iff :
    CountableMeetsAt (⊥ : BoundedJoinIdeal μ.nullPieces) ↔
      Nonempty (Set.Iic (SupSet.sSup μ.nullPieces) ≃o BoundedJoinIdeal μ.nullPieces) := by
  refine ⟨fun h => ⟨μ.randomComplementInterval fit
    ((μ.completion_complemented_iff fit env full).mp h)⟩, ?_⟩
  rintro ⟨e⟩
  exact countableMeets_bot.map_bot ((comapOrderIso _).trans e)

/-- Under detection this is an exact intrinsic test for realization,
even by arbitrary region lattices with no prescribed action on pieces. -/
theorem completion_iff (det : μ.NullDetects) :
    CountableMeetsAt (⊥ : BoundedJoinIdeal μ.nullPieces) ↔
      Nonempty (SigmaSublocale X ≃o BoundedJoinIdeal μ.nullPieces) := by
  refine ⟨fun h => ?_, fun ⟨e⟩ => countableMeets_bot.map_bot e⟩
  have le (A : SigmaSublocale X) : A ≤ SupSet.sSup μ.nullPieces :=
    det.le fit fun _ _ null => _root_.le_sSup null
  let e : SigmaSublocale X ≃o Set.Iic (SupSet.sSup μ.nullPieces) :=
    ⟨⟨fun A => ⟨A, le A⟩, Subtype.val, fun _ => rfl, fun _ => rfl⟩, Iff.rfl⟩
  exact ⟨e.trans (μ.randomComplementInterval fit
    ((μ.completion_complemented_iff fit env full).mp h))⟩

end SigmaValuation
