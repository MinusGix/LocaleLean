/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.SolutionOrder
import LocaleLean.Integration.StakeRefinements
import LocaleLean.Integration.ClopenLimits

/-! # No minimal observer for the reversing stake

The one-step jumps are clopen tests. At all accuracies together their
deadline patches agree with those of the future swings.
-/

namespace CantorSpace.Stake
open LocaleLean.Integration Conditioning ObservationFiltration TailLaw NoAlarm
open SigmaCompleteLattice
noncomputable section
local notation "H" => Hull randomValuation random_fitted
local notation "J" => embed randomValuation random_fitted

/-- Seeing a large single jump at n takes just n+1 coins. -/
def jump (k n : ℕ) : RandomOpens :=
  (prefixObservation (n+1)).large (account (n+1) - account n) (1 / (k + 1 : ℝ))

theorem jump_clopen (k n : ℕ) : IsComplemented (jump k n) :=
  ((prefixObservation (n+1)).decides_large _ _).isComplemented

private theorem jump_size (x : ℕ → Bool) (n : ℕ) :
    |(prefixObservation (n+1)).quote (account (n+1) - account n) (word x (n+1))| =
      |stake x n| := by
  let P := prefixObservation (n+1)
  have sub (w : P.Index) : P.quote (account (n+1) - account n) w =
      P.quote (account (n+1)) w - P.quote (account n) w := by
    unfold Observation.quote
    rw [← SignedLayer.integralOnL_apply, map_sub, sub_div]
    rfl
  unfold P at sub
  rw [sub (word x (n+1)), quoted x le_rfl, quoted x (Nat.le_succ _), change_size]

private theorem cell_le_jump {k n : ℕ} (x : ℕ → Bool) (gt : 1 / (k + 1 : ℝ) < |stake x n|) :
    cell x (n+1) ≤ jump k n :=
  (prefixObservation (n+1)).cell_le_large _ _ _ (by rwa [jump_size])

theorem jump_antitone (k) : Antitone (jump k) := by
  intro n m le
  apply Finset.sup_le
  intro w h
  let x := pad (n := m+1) w
  have e : word x (m+1) = w := funext (pad_eq w)
  have gt : 1 / (k + 1 : ℝ) <
      |(prefixObservation (m+1)).quote (account (m+1) - account m) w| :=
    (Finset.mem_filter.mp h).2
  rw [← e, jump_size] at gt
  rw [← e]
  exact (cell_anti x (Nat.succ_le_succ le)).trans (cell_le_jump x (gt.trans_le (stake_le x le)))

theorem jump_le_violations (k n) : jump k n ≤ violations k n := by
  unfold violations swings
  apply le_trans _ (le_σSup _ 0)
  apply le_trans _ (le_σSup _ 1)
  exact le_rfl

/-- The size of the next change bounds all subsequent swings up to
a factor of three. This includes the case when the final time is n. -/
theorem violations_le_jump (k : ℕ) :
    ∃ r, ∀ n, violations k n ≤ jump r n := by
  obtain ⟨r, lt⟩ := exists_nat_one_div_lt (show 0 < 1 / (k + 1 : ℝ) / 3 by positivity)
  refine ⟨r, fun n => ?_⟩
  obtain ⟨V, c⟩ := jump_clopen r n
  apply Disjoint.le_of_codisjoint _ c.symm.codisjoint
  rw [disjoint_iff]
  apply (swings_off_iff (F := coinReports) (s := account) (b := SigmaFrameHom.id)
    (V := V) (t := 1 / (k + 1 : ℝ)) (N := n)).mpr
  intro i hi m hm w hit
  let x := pad (n := m) w
  have e : word x m = w := funext (pad_eq w)
  rw [← e] at hit ⊢
  change |(prefixObservation m).quote (account m) (word x m) -
    (prefixObservation m).quote (account i) (word x m)| ≤ _
  rw [quoted x le_rfl, quoted x hm]
  rcases Nat.eq_or_lt_of_le hm with rfl | h
  · rw [sub_self, abs_zero]
    positivity
  have bound : |stake x n| ≤ 1 / (r + 1 : ℝ) := by
    by_contra! gt
    have le := (cell_anti x (show n+1 ≤ m by omega)).trans (cell_le_jump x gt)
    exact hit (bot_unique ((inf_le_inf_right V le).trans c.inf_eq_bot.le))
  exact (future x hm).trans ((mul_le_mul_of_nonneg_left
    ((stake_le x hi).trans bound) (by norm_num : (0 : ℝ) ≤ 3)).trans (by linarith))

/-- The equivalence holds after any change of observer and on any patch. -/
theorem jump_iff {Y : Type*} [SigmaFrame Y] (b : RandomOpens →σ Y) (W : Y) :
    On jump b W ↔ On violations b W := by
  constructor
  · intro h k
    obtain ⟨r, sub⟩ := violations_le_jump k
    obtain ⟨n, off⟩ := h r
    exact ⟨n, bot_unique ((inf_le_inf_right _ (b.monotone (sub n))).trans off.le)⟩
  intro h k
  obtain ⟨n, off⟩ := h k
  exact ⟨n, bot_unique ((inf_le_inf_right _ (b.monotone (jump_le_violations k n))).trans off.le)⟩

theorem solves_jump_iff (S : Set H) :
    Solves randomValuation random_fitted jump S ↔
      Solves randomValuation random_fitted violations S := by
  simp only [Solves, jump_iff]

/-- A single solution below any countable list of solutions, for any
positive budget on the mean of the integer displayed. -/
theorem common_below {S : ℕ → Set H} (fam : ∀ i, ReportFamily J (S i))
    (solve : ∀ i, Solves randomValuation random_fitted violations (S i))
    {ε : ℝ} (he : 0 < ε) :
    ∃ T, Cheap randomValuation random_fitted ε T ∧
      Solves randomValuation random_fitted violations T ∧ ∀ i, T ⊆ S i := by
  obtain ⟨T, cost, good, le⟩ := clopen_below random_fitted jump_antitone jump_clopen
    fam (fun i => (solves_jump_iff _).mpr (solve i)) he
  exact ⟨T, cost, (solves_jump_iff _).mp good, le⟩

/-- Any countable list of additional tests can be avoided *inside*
a specified solution. -/
theorem omit_reports {S : Set H} (s : ReportFamily J S)
    (solve : Solves randomValuation random_fitted violations S)
    {F : ℕ → H} (fresh : ∀ i, F i ∉ Set.range J) {ε : ℝ} (he : 0 < ε) :
    ∃ T, Cheap randomValuation random_fitted ε T ∧
      Solves randomValuation random_fitted violations T ∧ T ⊆ S ∧ ∀ i, F i ∉ T := by
  have free (i) : ¬ TraceOpen randomValuation random_fitted jump (F i) := by
    obtain ⟨T, cost, good, miss⟩ := avoid_report (fresh i) he
    exact fun h => miss (Refinement.contains_trace random_fitted
      (Cheap.refinement random_fitted cost) ((solves_jump_iff _).mpr good) h)
  obtain ⟨T, cost, good, sub, miss⟩ := clopen_avoid_list random_fitted jump_antitone
    jump_clopen s ((solves_jump_iff _).mpr solve) free he
  exact ⟨T, cost, (solves_jump_iff _).mp good, sub, miss⟩

/-- Every countable list of solutions admits a common strictly
coarser solution. In particular there is no minimal solution and
no countable coinitial family. -/
theorem strictly_below {S : ℕ → Set H} (fam : ∀ i, ReportFamily J (S i))
    (solve : ∀ i, Solves randomValuation random_fitted violations (S i))
    {ε : ℝ} (he : 0 < ε) :
    ∃ T, Cheap randomValuation random_fitted ε T ∧
      Solves randomValuation random_fitted violations T ∧ ∀ i, T ⊂ S i := by
  obtain ⟨R, cost, ok, sub⟩ := common_below fam solve he
  obtain ⟨U, cheap, good, outside⟩ := no_weakest he ok
  obtain ⟨F, mem, miss⟩ := Set.not_subset.mp outside
  have fresh : F ∉ Set.range J := fun h => miss ((Cheap.refinement random_fitted cheap).1 h)
  obtain ⟨T, c, solved, le, omitF⟩ := omit_reports
    ((Cheap.refinement random_fitted cost).family random_fitted) ok (F := fun _ => F)
    (fun _ => fresh) he
  exact ⟨T, c, solved, fun i => (Set.ssubset_iff_of_subset (le.trans (sub i))).mpr
    ⟨F, sub i mem, omitF 0⟩⟩

theorem no_minimal {S : Set H} (ref : Refinement randomValuation random_fitted S)
    (solve : Solves randomValuation random_fitted violations S) {ε : ℝ} (he : 0 < ε) :
    ∃ T, Refinement randomValuation random_fitted T ∧ Cheap randomValuation random_fitted ε T ∧
      Solves randomValuation random_fitted violations T ∧ T ⊂ S := by
  obtain ⟨T, cost, good, sub⟩ := strictly_below (S := fun _ => S)
    (fun _ => ref.family random_fitted) (fun _ => solve) he
  exact ⟨T, Cheap.refinement random_fitted cost, cost, good, sub 0⟩

theorem jump_rows (k) : Deadlines SigmaFrameHom.id (jump k) := by
  obtain ⟨W, cov, ok⟩ := local_cauchy k
  refine ⟨W, cov, fun i => ?_⟩
  obtain ⟨n, off⟩ := ok i
  exact ⟨n, bot_unique ((inf_le_inf_right _ (jump_le_violations k n)).trans off.le)⟩

theorem jump_fails : ¬ Solves randomValuation random_fitted jump (Set.range J) := by
  intro solve
  obtain ⟨T, cost, _, out⟩ :=
    no_weakest (show (0 : ℝ) < 1 by norm_num) ((solves_jump_iff _).mp solve)
  exact out (Cheap.refinement random_fitted cost).1

/-- Exact cofinal type for the actual swing questions. The parameter
P allows either all fitted refinements or just cheap integer displays. -/
theorem stake_order {ε : ℝ} (he : 0 < ε) {P : Set H → Prop}
    (family : ∀ S, P S → ReportFamily J S)
    (accept : ∀ S, Cheap randomValuation random_fitted ε S → P S) :
    TukeyEquiv (Coarsens randomValuation random_fitted violations P) Dominates := by
  obtain ⟨B, detect⟩ := NullPieces.prefix_basis
  have eq : Solves randomValuation random_fitted jump =
      Solves randomValuation random_fitted violations :=
    funext fun S => propext (solves_jump_iff S)
  have h := solution_order random_fitted randomValuation_faithful jump_antitone
    jump_clopen jump_rows ⟨fun i => (B i).elt, detect⟩ jump_fails he family accept
  unfold Coarsens at h ⊢
  rwa [eq] at h

theorem fitted_order :
    TukeyEquiv (Coarsens randomValuation random_fitted violations
      (Refinement randomValuation random_fitted)) Dominates :=
  stake_order (show (0 : ℝ) < 1 by norm_num)
    (fun _ r => r.family random_fitted) (fun _ c => c.refinement random_fitted)

theorem cheap_order {ε : ℝ} (he : 0 < ε) :
    TukeyEquiv (Coarsens randomValuation random_fitted violations
      (Cheap randomValuation random_fitted ε)) Dominates :=
  stake_order he (fun _ c => (c.refinement random_fitted).family random_fitted) (fun _ c => c)

end
end CantorSpace.Stake
