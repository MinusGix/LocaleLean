/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/

import LocaleLean.Integration.DenseSchedules
import LocaleLean.Integration.RemovalProfiles
import LocaleLean.Integration.StakeLogic
import LocaleLean.Integration.DenseSurvivor
import LocaleLean.Integration.DetectNull

/-! # The reversing stake has a genuine common obstruction

The divergence sublocale is empty. There is nevertheless a nonempty
null sublocale that all observers supplying simultaneous deadlines
must remove. It has no nonempty Gδ part. Every null Gδ enlargement
can be removed exactly at arbitrarily small mean integer cost.
-/

open scoped ENNReal

namespace CantorSpace.Stake
open LocaleLean.Integration Conditioning ObservationFiltration NoAlarm
open EventTask SigmaCompleteLattice SigmaValuation TailLaw ReportFamily
open SigmaSublocale (IsGDelta openSub)
noncomputable section
local notation "X" => RandomOpens
local notation "μ" => randomValuation
local notation "H" => Hull randomValuation random_fitted
local notation "J" => embed randomValuation random_fitted
local notation "M" => mass randomValuation random_fitted

theorem stake_basis : Certification.HasBasis X := by
  obtain ⟨B, detect⟩ := NullPieces.prefix_basis
  exact ⟨fun i => (B i).elt, detect⟩

theorem zero_deadline : ⊥ ∈ deadlineTask := fun _ => ⟨0, inf_bot_eq _⟩

theorem deadline_possible : EventTask.Solves (deadlineTask : Set H) Set.univ := by
  obtain ⟨a, _, ok⟩ := cheap_cells (show (0 : ℝ) < 1 by norm_num)
  exact ⟨cells a, label_cover a, fun i => ⟨trivial, ok i⟩⟩

theorem closed_deadline : ClosedAnswers J deadlineTask :=
  deadline_closed (A := violations) (fun _ => Iff.rfl)

def deadlineObstruction := obstruction J deadlineTask ⊤

theorem obstruction_ne : deadlineObstruction ≠ ⊥ :=
  fun empty => no_priority (resolution_of_empty zero_deadline empty)

theorem obstruction_null : randomValuation.outerSub deadlineObstruction = 0 :=
  (feasible_iff_null zero_deadline).mp deadline_possible

variable {Z : SigmaSublocale X}

theorem all_schedules : Z ≤ deadlineObstruction ↔
    ∀ f : ℕ → ℕ, Z ≤ openSub (σSup fun k => violations k (f k)) := by
  rw [deadlineObstruction, deadline_formula (A := violations) (fun _ => Iff.rfl),
    ran_eq_top_of_faithful random_fitted randomValuation_faithful, and_iff_right le_top]

theorem obstruction_no_gdelta (g : IsGDelta Z) (sub : Z ≤ deadlineObstruction) : Z = ⊥ := by
  have eq : Z ⊓ Random.ran μ = Z := by
    rw [ran_eq_top_of_faithful random_fitted randomValuation_faithful, inf_top_eq]
  exact eq.symm.trans (deadline_no_gdelta stake_basis (A := violations) (P := deadlineTask)
    (fun _ => Iff.rfl) (fun _ => swings_antitone _ _ _) local_cauchy g (inf_le_left.trans sub))

theorem deadline_separation :
    coinReports.divergence account = ⊥ ∧ deadlineObstruction ≠ ⊥ ∧
      randomValuation.outerSub deadlineObstruction = 0 ∧ ¬ IsGDelta deadlineObstruction :=
  ⟨empty_divergence, obstruction_ne, obstruction_null,
    fun g => obstruction_ne (obstruction_no_gdelta g le_rfl)⟩

theorem forced_obstruction :
    (∀ S, Refinement μ random_fitted S → EventTask.Solves (deadlineTask : Set H) S →
      Removes J Z S) ↔ Z ≤ deadlineObstruction := by
  rw [closed_deadline.forced_removal deadline_possible,
    ran_eq_top_of_faithful random_fitted randomValuation_faithful, inf_top_eq]
  rfl

theorem forced_cheap_obstruction {ε : ℝ} (pos : 0 < ε) :
    (∀ a : Set ℕ →σ H, Search.mean M a < ENNReal.ofReal ε → Sufficient deadlineTask a →
      Removes J Z (labelReports J a)) ↔ Z ≤ deadlineObstruction := by
  rw [closed_deadline.forced_cheap deadline_possible deadline_join pos,
    ran_eq_top_of_faithful random_fitted randomValuation_faithful, inf_top_eq]
  rfl

theorem exact_cheap_obstruction {ε : ℝ} (pos : 0 < ε) :
    (∃ a : Set ℕ →σ H, Search.mean M a < ENNReal.ofReal ε ∧ Sufficient deadlineTask a ∧
      RemovesExactly J Z (labelReports J a)) ↔
    deadlineObstruction ≤ Z ∧ IsGDelta Z ∧ randomValuation.outerSub Z = 0 :=
  (closed_deadline.cheap_exact_iff zero_deadline deadline_join pos).trans
    (closed_deadline.exact_faithful_iff zero_deadline randomValuation_faithful)

theorem rare_overlaps {ε : ℝ} (pos : 0 < ε) :
    sSup {Y | ∃ A K : H, IsCompl A K ∧ M A < ENNReal.ofReal ε ∧
      Y = deadlineObstruction ⊓ (carrier J A ⊓ carrier J K)} = deadlineObstruction :=
  join_decisions stake_basis (obstruction_le_ran zero_deadline) obstruction_null pos

variable {ι : Type*}

theorem obstruction_size [Nonempty ι] :
    GDeltaIndex μ deadlineObstruction ι ↔ DominatingIndex ι :=
  deadline_size stake_basis (A := violations) (fun _ => Iff.rfl)
    (fun _ => swings_antitone _ _ _) local_cauchy obstruction_ne

theorem every_piece (sub : Z ≤ deadlineObstruction) (nz : Z ≠ ⊥)
    (size : GDeltaIndex μ Z ι) : DominatingIndex ι :=
  deadline_factors stake_basis (A := violations) (P := deadlineTask) (fun _ => Iff.rfl)
    (fun _ => swings_antitone _ _ _) local_cauchy sub nz size

theorem fitted_tests_size [Nonempty ι] :
    (∃ S : ι → Set H, (∀ i, Refinement μ random_fitted (S i)) ∧
      (∀ i, EventTask.Solves (deadlineTask : Set H) (S i)) ∧
      TestsRemoval μ random_fitted deadlineTask S) ↔ DominatingIndex ι :=
  (closed_deadline.tests_iff deadline_possible).trans obstruction_size

theorem cheap_tests_size [Nonempty ι] {ε : ℝ} (pos : 0 < ε) :
    (∃ a : ι → Set ℕ →σ H, (∀ i, Search.mean M (a i) < ENNReal.ofReal ε) ∧
      (∀ i, Sufficient deadlineTask (a i)) ∧
      TestsRemoval μ random_fitted deadlineTask (fun i => labelReports J (a i))) ↔
      DominatingIndex ι :=
  (closed_deadline.cheap_tests_iff deadline_possible deadline_join pos).trans obstruction_size

theorem fitted_removal_order :
    TukeyEquiv (RemovesFewer J (fun S => Refinement μ random_fitted S ∧
      EventTask.Solves (deadlineTask : Set H) S)) Dominates :=
  deadline_order stake_basis (U := violations) (P := deadlineTask) (fun _ => Iff.rfl)
    (fun _ => swings_antitone _ _ _) local_cauchy obstruction_ne
    (show (0 : ℝ) < 1 by norm_num) (fun _ h => ⟨h.1.family random_fitted, h.2⟩)
    (fun _ h => ⟨h.label.decisions.refinement random_fitted, h.label.solves⟩)

theorem cheap_removal_order {ε : ℝ} (pos : 0 < ε) :
    TukeyEquiv (RemovesFewer J (Budget random_fitted deadlineTask ε)) Dominates :=
  deadline_order stake_basis (U := violations) (P := deadlineTask) (fun _ => Iff.rfl)
    (fun _ => swings_antitone _ _ _) local_cauchy obstruction_ne pos
    (fun _ h => ⟨h.label.decisions.1, h.label.solves⟩) (fun _ h => h)

end
end CantorSpace.Stake
