/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/

import LocaleLean.Integration.AlarmBet
import LocaleLean.Integration.TraceObserver
import LocaleLean.Integration.StakeInformation
import LocaleLean.Integration.DenseSurvivor
import LocaleLean.Integration.FullTasks

/-! # Martingale deadlines as a test of observational power

Deciding all old opens supplies a common cover of deadlines for
each L¹-bounded martingale. On random coins, even tolerance 1/2 for
one-jump bets forces these decisions. For an individual bet the
weakest refinement simply decides its eventual payment.
-/

open scoped LocaleIntegral
namespace LocaleLean.Integration.ObservationFiltration
open SigmaValuation SigmaCompleteLattice TailLaw Conditioning
open SigmaSublocale (IsFitted)
noncomputable section
universe u
variable {X Y : Type u} [SigmaFrame X] [SigmaFrame Y]
  {μ : SigmaValuation X} [IsFiniteValuation μ] {ν : SigmaValuation Y} [IsFiniteValuation ν]
  {b : X →σ Y} {F : ObservationFiltration μ} {s : ℕ → L¹ₗ μ}

/-- Each martingale gets its own cover. One such cover works for
every requested accuracy for that martingale. -/
theorem Martingale.common_of_decides (mart : F.Martingale s)
    {B : ℝ} (hb : ∀ n, ‖s n‖ ≤ B) (faith : Random.IsFaithful ν)
    (hm : ∀ U, ν (b U) = μ U) (dec : ∀ U, IsComplemented (b U)) :
    ∃ W : ℕ → Y, σSup W = ⊤ ∧
      ∀ i, On (fun k => F.swings s (1 / (k+1 : ℝ))) b (W i) := by
  obtain ⟨_, _, _, au⟩ := mart.almost_sure hb
  choose U small off using fun j : ℕ =>
    au.swings_small (show 0 < 1 / (j+1 : ℝ) by positivity)
  obtain ⟨W, cov, cp⟩ := cover_complements faith b hm small (fun j => dec (U j))
  refine ⟨W, cov, fun i k => ?_⟩
  obtain ⟨n, le⟩ := off i (1 / (k+1 : ℝ)) (by positivity)
  exact ⟨n, ((cp i).disjoint.mono_left (b.monotone le)).eq_bot⟩

namespace OneJump
variable {δ : ℝ} (h : F.OneJump s δ) (fit : IsFitted X)
  {S : Set (Hull μ fit)}

local notation "J" => embed μ fit

include h fit

theorem solves_iff (r : ReportFamily J S) :
    Solves μ fit (fun k => F.swings s (1 / (k+1 : ℝ))) S ↔
      ReportFamily.Decides J S (ever F s) := by
  constructor
  · rintro ⟨W, cov, ok⟩
    obtain ⟨C, c⟩ := complemented μ fit (ever F s)
    refine ⟨C, ?_, c⟩
    rw [← inf_top_eq C, ← cov, SigmaFrame.inf_σSup_eq]
    apply r.join
    intro i
    obtain ⟨k, lt⟩ := exists_nat_one_div_lt h.pos
    obtain ⟨n, quiet⟩ := (ok i).2 k
    dsimp only at quiet
    rw [h.swings_eq (by positivity) lt, late, map_inf, inf_assoc] at quiet
    have d := (paid F s n).isCompl'
    have sub : (paid F s n).elt ≤ ever F s := le_σSup (fun j => (paid F s j).elt) n
    have eq : C ⊓ W i = J (paid F s n).compl ⊓ W i := by
      refine le_antisymm (inf_le_inf_right _
        ((map_compl_pair J d).Antitone c ((J).monotone sub))) (le_inf ?_ inf_le_right)
      exact c.le_right_iff.mpr (disjoint_iff.mpr quiet).symm
    rw [eq]
    exact r.inf (r.old _) (ok i).1
  rintro ⟨C, mem, c⟩
  refine ⟨fun n => J (paid F s n).elt ⊔ C, ?_, fun i =>
    ⟨r.sup (r.old _) mem, fun k => ⟨i, ?_⟩⟩⟩
  · rw [← σSup_sup_eq, ← SigmaFrameHom.map_σSup]
    exact c.sup_eq_top
  have le := (J).monotone (h.swings_le (show 0 ≤ 1 / (k+1 : ℝ) by positivity) i)
  rw [late, map_inf] at le
  rw [inf_sup_left, ((map_compl_pair J (paid F s i).isCompl').symm.disjoint.mono_left
    (le.trans inf_le_right)).eq_bot, (c.disjoint.mono_left (le.trans inf_le_left)).eq_bot,
    sup_bot_eq]

/-- A single indicator price suffices, and all its open tests are
forced in every fitted solution. -/
theorem least :
    IsLeast {S | Refinement μ fit S ∧
      Solves μ fit (fun k => F.swings s (1 / (k+1 : ℝ))) S}
      (tests μ fit (fun _ : ℕ => ever F s) Set.univ) := by
  let A := fun _ : ℕ => ever F s
  have ref := decisions_refinement fit μ A
  refine ⟨⟨ref, (h.solves_iff fit (ref.family fit)).mpr ?_⟩, ?_⟩
  · obtain ⟨V, d⟩ := request_decided μ fit (E := A) (Set.mem_univ 0)
    exact ⟨_, V.property, map_compl_pair (incl fit (decisions μ A)) d⟩
  intro T ok
  have t := ok.1.family fit
  exact tests_le_of_decides fit t fun _ _ => (h.solves_iff fit t).mp ok.2

end OneJump
end
end LocaleLean.Integration.ObservationFiltration

namespace CantorSpace.AlarmBet
open LocaleLean.Integration Conditioning ObservationFiltration TailLaw
open NoAlarm (random_fitted)
open SigmaCompleteLattice SigmaValuation
noncomputable section

theorem least (U : RandomOpens) :
    IsLeast {S | Refinement randomValuation random_fitted S ∧
      Solves randomValuation random_fitted
        (fun k => coinReports.swings (account U) (1 / (k+1 : ℝ))) S}
      (tests randomValuation random_fitted (fun _ : ℕ => U) Set.univ) := by
  simpa only [ever_eq] using (jumps U).least random_fitted

variable {ι : Type*} (x : ι → L¹ₗ randomValuation)

theorem full_iff_bounded_empty :
    Function.Bijective (incl random_fitted x) ↔
      ∀ s, coinReports.Martingale s →
        (∀ n w, |(prefixObservation n).quote (s n) w| ≤ 1) →
        coinReports.divergence s = ⊥ →
        Deadlines (base random_fitted x) (coinReports.swings s (1/2)) := by
  constructor
  · intro full s _ _ empty
    apply (full_iff_empty_deadlines random_fitted x random_clopen_cover).mp full
    · exact swings_antitone _ _ _
    apply bot_unique
    rw [← empty]
    convert SigmaSublocale.le_iSup
      (fun k => SigmaSublocale.iInf fun N =>
        SigmaSublocale.openSub (coinReports.swings s (1 / (k+1 : ℝ)) N)) 1 using 1
    · norm_num
    · rfl
  intro test
  exact (full_iff_alarm x).mpr fun U => test _ (fair U) (bounded U) (empty U)

/-- Testing the ternary bets suffices for the whole class of L¹-bounded
martingales. The cover here depends on the filtration and the process. -/
theorem full_iff_martingales :
    Function.Bijective (incl random_fitted x) ↔
      ∀ (F : ObservationFiltration randomValuation) s, F.Martingale s →
        (∃ B : ℝ, ∀ n, ‖s n‖ ≤ B) → ∃ W : ℕ → Space random_fitted x,
          σSup W = ⊤ ∧ ∀ i,
            On (fun k => F.swings s (1 / (k+1 : ℝ))) (base random_fitted x) (W i) := by
  constructor
  · rintro full F s mart ⟨B, hb⟩
    exact mart.common_of_decides hb (law_faithful _ _) (law_base _ _)
      ((incl_bijective_iff _ _).mp full)
  intro test
  exact (incl_bijective_iff _ _).mpr fun U =>
    (common_iff U _).mp (test _ _ (fair U) (uniform U).bounded)


variable {Y : Type} [SigmaFrame Y] (b : RandomOpens →σ Y)

/-- Relative to any report, an arbitrarily cheap old alarm can
remain dense for the old tests on that report. -/
theorem small_dense_on (D : Y) {ε : ℝ} (pos : 0 < ε) :
    ∃ U, (randomValuation U).toReal < ε ∧
      ∀ V, b V ⊓ D ≠ ⊥ → b V ⊓ D ⊓ b U ≠ ⊥ := by
  obtain ⟨B, detect⟩ := NullPieces.prefix_basis
  let A (n) := b (B n).elt ⊓ D
  obtain ⟨U, small, dense⟩ := small_union (μ := randomValuation) pos
    (fun n V => A n ≠ ⊥ → A n ⊓ b V ≠ ⊥) (fun n => CountablePrices.small_hit b (A n))
  refine ⟨U, small, fun V hit off => ?_⟩
  obtain ⟨n, le, ne⟩ := EventTask.basis_hit b (U := fun i => (B i).elt) detect hit
  obtain ⟨T, sub, ok⟩ := dense n
  exact ok ne (bot_unique ((inf_le_inf le (b.monotone sub)).trans off.le))

/-- Even the full observer has no positive report with deadlines
for all one-jump bets. The counterexample can have arbitrarily
small payment probability. The report may be chosen in any
measured extension, including extensions with extra randomness. -/
theorem no_universal_patch {ν : SigmaValuation Y} [IsFiniteValuation ν]
    (hm : ∀ V, ν (b V) = randomValuation V)
    {D : Y} (pos : ν D ≠ 0) {ε : ℝ} (he : 0 < ε) :
    ∃ U, (randomValuation U).toReal < ε ∧
      ∀ n, b (coinReports.swings (account U) (1/2) n) ⊓ D ≠ ⊥ := by
  obtain ⟨U, small, dense⟩ := small_dense_on b D
    (lt_min he (ENNReal.toReal_pos pos (ν.measure_ne_top D)))
  refine ⟨U, small.trans_le (min_le_left _ _), fun n off => ?_⟩
  let C := OneJump.paid coinReports (account U) n
  have sub : C.elt ≤ U := (le_σSup
    (fun j => (OneJump.paid coinReports (account U) j).elt) n).trans (ever_eq U).le
  have hit : b C.compl ⊓ D ≠ ⊥ := by
    intro miss
    have le := (map_compl_pair b C.isCompl').le_left_iff.mpr
      (disjoint_iff.mpr miss).symm
    have ge := ENNReal.toReal_mono (ν.measure_ne_top _) (ν.mono (le.trans (b.monotone sub)))
    rw [hm] at ge
    exact small.not_ge ((min_le_right _ _).trans ge)
  apply dense C.compl hit
  rw [(jumps U).swings_eq (by norm_num) (by norm_num), ever_eq,
    late, map_inf, inf_assoc, inf_comm] at off
  exact off

end
end CantorSpace.AlarmBet
