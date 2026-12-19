/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/

import LocaleLean.Integration.SmallCells

/-! # Choosing one neighborhood with specified finite prices

Prescribe target masses on a finite observation. Between two nested
opens we attain those masses cell by cell, raising them only when
necessary to include the smaller open. The total excess is at most
the mass of the smaller open.
-/

open scoped ENNReal Topology
namespace LocaleLean.Integration.AtZero
open SigmaCompleteLattice SigmaValuation Filter
open SigmaSublocale (openSub IsFitted)
noncomputable section
variable {X : Type*} [SigmaFrame X] {μ : SigmaValuation X} [IsFiniteValuation μ]
  {ν : SigmaValuation X} [IsProbabilityValuation ν] {U V : ℕ → X}

/-- The inner constraint already fits below the proposed masses. -/
def Fits (P : Observation μ) (ν : SigmaValuation X) (B : X) (d : ℝ) : Prop :=
  ∀ i, (μ (B ⊓ P.cell i)).toReal ≤ d * (ν (P.cell i)).toReal

/-- The proposed masses fit inside the outer open. -/
def Room (P : Observation μ) (ν : SigmaValuation X) (R : X) (d : ℝ) : Prop :=
  ∀ i, d * (ν (P.cell i)).toReal ≤ (μ (R ⊓ P.cell i)).toReal

omit [IsProbabilityValuation ν] in
private theorem fill (small : SmallCells μ) (P : Observation μ) {B R : X} (le : B ≤ R)
    {d : ℝ} (space : Room P ν R d) :
    ∃ D, B ≤ D ∧ D ≤ R ∧ ∀ i, (μ (D ⊓ P.cell i)).toReal =
      max (d * (ν (P.cell i)).toReal) (μ (B ⊓ P.cell i)).toReal := by
  choose E sub cap val using fun i => small.between (inf_le_inf_right (P.cell i) le)
    (le_max_right _ _) (max_le (space i)
      (ENNReal.toReal_mono (μ.measure_ne_top _) (μ.mono (inf_le_inf_right _ le))))
  refine ⟨Finset.univ.sup E, ?_, Finset.sup_le (fun i _ => (cap i).trans inf_le_left), ?_⟩
  · calc
      B = B ⊓ Finset.univ.sup P.cell := by rw [P.cover, inf_top_eq]
      _ ≤ _ := by
        rw [Finset.sup_inf_distrib_left]
        exact Finset.sup_le fun i hi => (sub i).trans (Finset.le_sup hi)
  intro i
  have eq : Finset.univ.sup E ⊓ P.cell i = E i := by
    refine le_antisymm ?_ (le_inf (Finset.le_sup (Finset.mem_univ _)) ((cap i).trans inf_le_right))
    rw [Finset.sup_inf_distrib_right]
    apply Finset.sup_le
    intro j _
    by_cases h : j = i
    · subst j
      exact inf_le_left
    exact ((P.disjoint h).mono_left ((cap j).trans inf_le_right)).le_bot.trans bot_le
  rw [eq, val]

/-- Simultaneous multiplicative lower bounds on *all* events decided
by P. If the inner constraint fits, all of these prices are exact. -/
theorem calibrate (small : SmallCells μ) (P : Observation μ) {B R : X} (le : B ≤ R)
    {d : ℝ} (pos : 0 < d) (space : Room P ν R d) :
    ∃ D, B ≤ D ∧ D ≤ R ∧
      (∀ W, P.Decides W → d * (ν W).toReal ≤ (μ (D ⊓ W)).toReal ∧
        (Fits P ν B d → (μ (D ⊓ W)).toReal = d * (ν W).toReal)) ∧
      (μ D).toReal ≤ d + (μ B).toReal := by
  obtain ⟨D, sub, cap, val⟩ := fill small P le space
  refine ⟨D, sub, cap, fun W h => ?_, ?_⟩
  · rw [← sum_cell_mass P ν W, Finset.mul_sum, ← sum_cell_mass P μ (D ⊓ W)]
    constructor
    · apply Finset.sum_le_sum
      intro i _
      rw [inf_assoc]
      rcases h i with l | a
      · rw [inf_eq_right.mpr l, val]
        exact le_max_left _ _
      rw [a.symm.eq_bot]
      simp
    intro ok
    apply Finset.sum_congr rfl
    intro i _
    rw [inf_assoc]
    rcases h i with l | a
    · rw [inf_eq_right.mpr l, val, max_eq_left (ok i)]
    rw [a.symm.eq_bot]
    simp
  · have total : ∑ i, d * (ν (P.cell i)).toReal = d := by
      rw [← Finset.mul_sum, ← ENNReal.toReal_sum (fun i _ => ν.measure_ne_top _),
        P.sum_mass, IsProbabilityValuation.measure_top, ENNReal.toReal_one, mul_one]
    rw [← sum_cell_mass P μ D, ← sum_cell_mass P μ B]
    calc
      _ ≤ ∑ i, (d * (ν (P.cell i)).toReal + (μ (B ⊓ P.cell i)).toReal) := by
        apply Finset.sum_le_sum
        intro i _
        rw [val]
        exact max_le (le_add_of_nonneg_right ENNReal.toReal_nonneg)
          (le_add_of_nonneg_left (mul_nonneg pos.le ENNReal.toReal_nonneg))
      _ = _ := by rw [Finset.sum_add_distrib, total]

omit [IsProbabilityValuation ν] in
theorem Compatible.room (h : Compatible μ ν U) (P : Observation μ) (j : ℕ) :
    ∃ d : ℝ, 0 < d ∧ Room P ν (U j) d := by
  let d (n : ℕ) : ℝ := 1 / (n + 1 : ℝ)
  have lim : Tendsto d atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have good : ∀ᶠ n in atTop, Room P ν (U j) (d n) := by
    unfold Room
    apply eventually_all.mpr
    intro i
    by_cases z : μ (U j ⊓ P.cell i) = 0
    · exact Eventually.of_forall fun n => by rw [z, h j _ z]; simp
    have l := lim.mul_const (ν (P.cell i)).toReal
    rw [zero_mul] at l
    exact (l.eventually (gt_mem_nhds (ENNReal.toReal_pos z (μ.measure_ne_top _)))).mono
      fun _ e => e.le
  obtain ⟨n, hn⟩ := good.exists
  exact ⟨d n, by unfold d; positivity, hn⟩

end
end LocaleLean.Integration.AtZero
