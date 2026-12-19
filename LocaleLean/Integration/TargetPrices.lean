/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/

import LocaleLean.Integration.CalibrateCells

/-! # Approaching a prescribed law by conditioning at zero

At each stage calibrate every cell of the current observation. The
inner constraint enforces cofinality. If a target cell has price zero
and some old report already excludes it, the finite prices can be
matched exactly from the time they become decidable.
-/

open scoped ENNReal Topology
namespace LocaleLean.Integration.AtZero
open SigmaCompleteLattice SigmaValuation Filter
open SigmaSublocale (openSub IsFitted)
noncomputable section
variable {X : Type*} [SigmaFrame X] {μ : SigmaValuation X} [IsFiniteValuation μ]
  {ν : SigmaValuation X} [IsProbabilityValuation ν] {U V : ℕ → X}

/-- Every observable cell with target price zero eventually costs
zero inside an old report. -/
def ExcludesZeros (F : ObservationFiltration μ) (ν : SigmaValuation X) (U : ℕ → X) : Prop :=
  ∀ m i, ν ((F.atTime m).cell i) = 0 → ∃ k, μ (U k ⊓ (F.atTime m).cell i) = 0

/-- Once a question has been decided by the original observation,
the calibrated prices give the exact requested answer. -/
def Matches (F : ObservationFiltration μ) (ν : SigmaValuation X) (V : ℕ → X) : Prop :=
  ∀ n W, (F.atTime n).Decides W → price μ W (V n) = (ν W).toReal

private theorem eventually_fits (anti : Antitone U)
    (lim : Tendsto (fun n => (μ (U n)).toReal) atTop (𝓝 0))
    {F : ObservationFiltration μ} (ok : ExcludesZeros F ν U) (m : ℕ)
    {d : ℝ} (pos : 0 < d) :
    ∀ᶠ k in atTop, Fits (F.atTime m) ν (U k) d := by
  unfold Fits
  apply eventually_all.mpr
  intro i
  by_cases z : ν ((F.atTime m).cell i) = 0
  · obtain ⟨k, hk⟩ := ok m i z
    filter_upwards [eventually_ge_atTop k] with n hn
    have e := le_zero_iff.mp ((μ.mono (inf_le_inf_right _ (anti hn))).trans hk.le)
    rw [z, e]
    simp
  have p := mul_pos pos (ENNReal.toReal_pos z (ν.measure_ne_top _))
  filter_upwards [lim.eventually (gt_mem_nhds p)] with n hn
  exact (ENNReal.toReal_mono (μ.measure_ne_top _) (μ.mono inf_le_left)).trans hn.le

private theorem neighborhood (small : SmallCells μ) (anti : Antitone U)
    (lim : Tendsto (fun n => (μ (U n)).toReal) atTop (𝓝 0))
    (h : Compatible μ ν U) (F : ObservationFiltration μ) (m j : ℕ)
    {ε : ℝ} (pos : 0 < ε) :
    ∃ k D, j ≤ k ∧ U k ≤ D ∧ D ≤ U j ∧ 0 < (μ D).toReal ∧
      ∀ W, (F.atTime m).Decides W →
        (ν W).toReal / (1 + ε) ≤ price μ W D ∧
        (ExcludesZeros F ν U → price μ W D = (ν W).toReal) := by
  obtain ⟨d, hd, space⟩ := h.room (F.atTime m) j
  have exactIf : ∀ᶠ k in atTop, ExcludesZeros F ν U → Fits (F.atTime m) ν (U k) d := by
    by_cases ok : ExcludesZeros F ν U
    · exact (eventually_fits anti lim ok m hd).mono fun _ hh _ => hh
    exact Eventually.of_forall fun _ hh => (ok hh).elim
  obtain ⟨k, ge, ok, cheap⟩ := ((eventually_ge_atTop j).and
    (exactIf.and (lim.eventually (gt_mem_nhds (mul_pos hd pos))))).exists
  obtain ⟨D, lo, hi, costs, cap⟩ := calibrate small _ (anti ge) hd space
  have top := costs ⊤ (fun _ => Or.inl le_top)
  rw [IsProbabilityValuation.measure_top, ENNReal.toReal_one, mul_one, inf_top_eq] at top
  have dp := hd.trans_le top.1
  have bound : (μ D).toReal ≤ d * (1 + ε) := by
    rw [mul_add, mul_one]
    exact cap.trans (add_le_add le_rfl cheap.le)
  refine ⟨k, D, ge, lo, hi, dp, fun W hw => ⟨?_, fun ex => ?_⟩⟩
  · rw [price, div_le_div_iff₀ (by positivity) dp]
    exact (mul_le_mul_of_nonneg_left bound ENNReal.toReal_nonneg).trans
      (by rw [← mul_assoc, mul_comm _ d]
          exact mul_le_mul_of_nonneg_right (costs _ hw).1 (by positivity))
  rw [price, (costs W hw).2 (ok ex), top.2 (ok ex), mul_div_cancel_left₀ _ hd.ne']

/-- A uniform finite-stage guarantee with a tolerance chosen separately
at each stage. The guarantee is simultaneous over all decided events. -/
theorem Compatible.finite_prices (h : Compatible μ ν U) (fit : IsFitted X)
    (small : SmallCells μ) (anti : Antitone U)
    (zero : μ.outerSub (SigmaSublocale.iInf fun n => openSub (U n)) = 0)
    (F : ObservationFiltration μ) {ε : ℕ → ℝ} (pos : ∀ n, 0 < ε n) :
    ∃ V, Approach μ U V ∧
      (∀ n W, (F.atTime n).Decides W → (ν W).toReal / (1 + ε n) ≤ price μ W (V n)) ∧
      (ExcludesZeros F ν U → Matches F ν V) := by
  have lim : Tendsto (fun n => (μ (U n)).toReal) atTop (𝓝 0) := by
    have t := tendsto_atTop_iInf (show Antitone (fun n => μ (U n)) from
      fun _ _ ge => μ.mono (anti ge))
    rw [← TailLaw.mass_decreasing _ fit anti, zero] at t
    exact (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp t
  choose next D spec using fun m j => neighborhood small anti lim h F m j (pos m)
  let k : ℕ → ℕ := Nat.rec 0 (fun n j => next n j + 1)
  let V (n : ℕ) := D n (k n)
  have ge (n : ℕ) : n ≤ k n := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih => exact Nat.succ_le_succ (ih.trans (spec n (k n)).1)
  have sub (n : ℕ) : V n ≤ U (k n) := (spec n (k n)).2.2.1
  have inc (n : ℕ) : U (k (n + 1)) ≤ V n :=
    (anti (Nat.le_succ (next n (k n)))).trans (spec n (k n)).2.1
  exact ⟨V, ⟨antitone_nat_of_succ_le fun n => (sub (n + 1)).trans (inc n),
    fun n => (spec n (k n)).2.2.2.1, fun n => (sub n).trans (anti (ge n)),
    fun n => ⟨_, inc n⟩⟩, fun n W hw => ((spec n (k n)).2.2.2.2 W hw).1,
    fun ex n W hw => ((spec n (k n)).2.2.2.2 W hw).2 ex⟩

end
end LocaleLean.Integration.AtZero
