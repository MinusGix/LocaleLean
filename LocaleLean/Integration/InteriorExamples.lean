/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.ObservationBoundary
import LocaleLean.Integration.CantorMeasureAlgebra
import LocaleLean.Integration.DoubleOrNothing

/-! # The two representation tests are independent on the fair-coin algebra

At one extreme we only report tautologies. At the other we allow every
event containing a long enough initial string of tails. Its closed events
are order dense, but two nonzero reports can never be disjoint.
-/

namespace CantorSpace.EventLogic
open LocaleLean.Integration LocaleLean.Integration.Conditioning SigmaValuation
open NoAlarm
open scoped ENNReal
noncomputable section

theorem original_arises : reports.observation.Arises m :=
  ⟨RandomOpens, inferInstance, randomValuation, inferInstance, random_fitted, reports, rfl⟩

theorem quiet_boundary : reports.observation.boundary quietEvent = quietEvent := by
  have ha : reports.interior (reports.map (NoAlarm.alarm)) = reports.map NoAlarm.alarm :=
    reports.interior_eq_iff.mpr ⟨_, rfl⟩
  change (reports.interior quietEvent ⊔ reports.interior quietEventᶜ)ᶜ = quietEvent
  rw [quiet_interior, bot_sup_eq, quietEvent, compl_compl, ha]

theorem quiet_boundary_after_price :
    (reports.refine random_fitted NoAlarm.alarmPrice).observation.boundary quietEvent = ⊥ := by
  apply (ObservationInterior.boundary_eq_bot_iff _ _).mpr
  refine ⟨quiet_after_price, ?_⟩
  rw [quietEvent, compl_compl]
  exact (reports.refine _ _).interior_eq_iff.mpr ⟨_, reports.refine_base _ _ _⟩

open Classical in
/-- Keep A when it contains a member of the decreasing sequence. -/
def along (t : ℕ → Events) (ht : Antitone t) : ObservationInterior Events where
  box A := if ∃ n, t n ≤ A then A else ⊥
  le A := by split <;> simp
  idem A := by split <;> simp_all
  top := ite_eq_left ⟨0, le_top⟩
  inf A B := by
    have iff' : (∃ n, t n ≤ A ⊓ B) ↔ (∃ n, t n ≤ A) ∧ (∃ n, t n ≤ B) := by
      constructor
      · rintro ⟨n, h⟩
        exact ⟨⟨n, h.trans inf_le_left⟩, ⟨n, h.trans inf_le_right⟩⟩
      rintro ⟨⟨n, h⟩, ⟨k, g⟩⟩
      exact ⟨max n k, le_inf ((ht (le_max_left _ _)).trans h)
        ((ht (le_max_right _ _)).trans g)⟩
    simp only [iff']
    by_cases ha : ∃ n, t n ≤ A <;> by_cases hb : ∃ n, t n ≤ B <;> simp [ha, hb]

theorem along_fixed {t : ℕ → Events} (ht : Antitone t) (A) :
    (along t ht).box A = A ↔ A = ⊥ ∨ ∃ n, t n ≤ A := by
  classical
  change (if ∃ n, t n ≤ A then A else ⊥) = A ↔ _
  split
  · simp_all
  · simp_all [eq_comm]

def trivialReports := along (fun _ => ⊤) antitone_const

theorem trivial_fixed (A) : trivialReports.box A = A ↔ A = ⊥ ∨ A = ⊤ := by
  simp [trivialReports, along_fixed]

theorem trivial_separates : trivialReports.RelativeSeparation := by
  intro A B ha _ bad
  rcases (trivial_fixed A).mp ha with rfl | rfl
  · exact (bad bot_le).elim
  exact ⟨⊥, ⊤, (trivial_fixed _).mpr (.inl rfl), trivialReports.top,
    top_sup_eq _, bad, inf_le_right.trans bot_le⟩

def streak (n : ℕ) : Events := reports.map (DoubleOrNothing.tails n)

theorem streak_anti : Antitone streak :=
  fun _ _ h => reports.map.monotone (DoubleOrNothing.tails_anti h)

theorem streak_mass (n) : (m (streak n)).toReal = (2⁻¹ : ℝ) ^ n := by
  rw [streak, reports.mass, DoubleOrNothing.mass]

theorem streak_ne_bot (n) : streak n ≠ ⊥ := by
  intro e
  have h := streak_mass n
  rw [e, m.map_bot, ENNReal.toReal_zero] at h
  exact (ne_of_gt (by positivity : (0 : ℝ) < (2⁻¹ : ℝ) ^ n)) h.symm

theorem streak_ne_top : streak 1 ≠ ⊤ := by
  intro e
  have h := streak_mass 1
  have ht : m ⊤ = 1 := by
    rw [← reports.map.map_top, reports.mass, IsProbabilityValuation.measure_top]
  rw [e, ht] at h
  norm_num at h

theorem trivial_not_dense : ¬ trivialReports.ClosedDense := by
  intro h
  obtain ⟨U, F, hu, c, ne, sub⟩ := h _ (streak_ne_bot 1)
  rcases (trivial_fixed U).mp hu with rfl | rfl
  · exact streak_ne_top (top_unique ((by simpa using c.sup_eq_top : F = ⊤).ge.trans sub))
  · exact ne (by simpa using c.inf_eq_bot)

def streakReports := along streak streak_anti

theorem streak_dense : streakReports.ClosedDense := by
  intro A ne
  have nz : m A ≠ 0 := fun h =>
    ne (reports.faithful _ _ bot_le (m.map_bot.trans h.symm)).symm
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one
    (ENNReal.toReal_pos nz (m.measure_ne_top A)) (by norm_num : (2⁻¹ : ℝ) < 1)
  have bad : ¬ A ≤ streak n := fun h => hn.not_ge
    ((ENNReal.toReal_mono (m.measure_ne_top _) (m.mono h)).trans (streak_mass n).le)
  let F := A ⊓ (streak n)ᶜ
  have le : streak n ≤ Fᶜ := by
    unfold F
    rw [compl_inf, compl_compl]
    exact le_sup_right
  refine ⟨Fᶜ, F, (along_fixed streak_anti _).mpr (.inr ⟨n, le⟩),
    isCompl_compl.symm, ?_, inf_le_left⟩
  intro e
  apply bad
  calc
    A = A ⊓ streak n ⊔ F := sup_inf_inf_compl.symm
    _ ≤ streak n := sup_le inf_le_right (e.le.trans bot_le)

theorem streak_not_separating : ¬ streakReports.RelativeSeparation := by
  intro sep
  obtain ⟨C, D, hc, hd, ht, out, sub⟩ := sep (streak 1) ⊥
    ((along_fixed streak_anti _).mpr (.inr ⟨1, le_rfl⟩)) (bot_unique (streakReports.le _))
    (fun h => streak_ne_bot 1 (bot_unique h))
  have nc : C ≠ ⊥ := fun e => streak_ne_top (by simpa [e] using ht)
  have nd : D ≠ ⊥ := fun e => out e.le
  obtain ⟨i, hi⟩ := ((along_fixed streak_anti _).mp hc).resolve_left nc
  obtain ⟨j, hj⟩ := ((along_fixed streak_anti _).mp hd).resolve_left nd
  exact streak_ne_bot (max i j) (bot_unique ((le_inf
    ((streak_anti (le_max_right _ _)).trans hj)
    ((streak_anti (le_max_left _ _)).trans hi)).trans sub))

theorem neither_arises : ¬ trivialReports.Arises m ∧ ¬ streakReports.Arises m :=
  ⟨fun h => trivial_not_dense ((trivialReports.arises_iff reports.faithful reports.boolean).mp h).1,
   fun h => streak_not_separating
     ((streakReports.arises_iff reports.faithful reports.boolean).mp h).2⟩

end
end CantorSpace.EventLogic
