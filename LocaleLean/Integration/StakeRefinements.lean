/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.DeadlineRefinements
import LocaleLean.Integration.DenseSurvivor
import LocaleLean.Integration.StakeInformation

/-! # No weakest observer for the reversing stake -/

namespace CantorSpace.Stake
open LocaleLean.Integration Conditioning ObservationFiltration TailLaw NoAlarm
open SigmaCompleteLattice
noncomputable section
local notation "H" => Hull randomValuation random_fitted
local notation "J" => embed randomValuation random_fitted

/-- The question indexed by k asks when all later swings are at most 1/(k+1). -/
def violations (k : ℕ) := coinReports.swings account (1 / (k + 1 : ℝ))

/-- Even among integer displays of arbitrarily small mean, every
proposed extra report can be avoided while solving all questions. -/
theorem avoid_report {F : H} (fresh : F ∉ Set.range J) {ε : ℝ} (he : 0 < ε) :
    ∃ S, Cheap randomValuation random_fitted ε S ∧
      Solves randomValuation random_fitted violations S ∧ F ∉ S := by
  obtain ⟨B, detect⟩ := NullPieces.prefix_basis
  exact cheap_avoid random_fitted randomValuation_faithful (A := violations)
    (fun _ => swings_antitone _ _ _) local_cauchy ⟨fun i => (B i).elt, detect⟩ fresh he

/-- No solution is below every cheap solution, even allowing the
candidate itself unrestricted cost or any family of tests in the hull. -/
theorem no_weakest {ε : ℝ} (he : 0 < ε) {S : Set H}
    (solve : Solves randomValuation random_fitted violations S) :
    ∃ T, Cheap randomValuation random_fitted ε T ∧
      Solves randomValuation random_fitted violations T ∧ ¬ S ⊆ T := by
  obtain ⟨W, cov, ok⟩ := solve
  have inj := injective_of_faithful randomValuation random_fitted randomValuation_faithful
  obtain ⟨i, ne⟩ : ∃ i, W i ≠ ⊥ := by
    by_contra! zero
    have eq : (⊤ : H) = ⊥ := cov.symm.trans (bot_unique (σSup_le _ _ fun i => (zero i).le))
    exact top_ne_bot (inj (by rw [SigmaFrameHom.map_top, SigmaFrameHom.map_bot, eq]))
  have fresh : W i ∉ Set.range J := by
    rintro ⟨V, e⟩
    have nz : V ≠ ⊥ := fun z => ne (by rw [← e, z, SigmaFrameHom.map_bot])
    obtain ⟨k, late⟩ := late_change V nz
    obtain ⟨N, off⟩ := (ok i).2 k
    apply late N
    apply inj
    rw [map_inf, e, SigmaFrameHom.map_bot]
    exact off
  obtain ⟨T, cost, good, miss⟩ := avoid_report fresh he
  exact ⟨T, cost, good, fun le => miss (le (ok i).1)⟩

end
end CantorSpace.Stake
