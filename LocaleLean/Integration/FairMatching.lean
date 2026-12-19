/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/

import LocaleLean.Integration.DiagonalLimits

/-! # Conditioning on longer and longer matching prefixes

Under the independent law, conditioning on n matching comparisons
agrees exactly with copying on all bets decided by n comparisons.
These prices converge on every old clopen. On the joint random
quotient the same finite calculations hold, but no probability law
can represent even the limiting probabilities of finite agreement.
-/

open scoped ENNReal
namespace LocaleLean.Integration.AtZero
open SigmaValuation

/-- Exact proportionality on cells implies exact conditional prices
on every question decided by the partition. -/
theorem price_of_cells {X : Type*} [SigmaFrame X] {μ ν : SigmaValuation X}
    [IsFiniteValuation μ] [IsFiniteValuation ν] (P : Observation μ)
    {B W : X} (pos : 0 < (μ B).toReal)
    (cells : ∀ i, μ (B ⊓ P.cell i) = μ B * ν (P.cell i))
    (hw : P.Decides W) : price μ W B = (ν W).toReal := by
  rw [price, div_eq_iff pos.ne', ← sum_cell_mass P μ (B ⊓ W), ← sum_cell_mass P ν W,
    Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [inf_assoc]
  rcases hw i with h | h
  · rw [inf_eq_right.mpr h, cells, ENNReal.toReal_mul, mul_comm]
  rw [h.symm.eq_bot]
  simp

end LocaleLean.Integration.AtZero

open SigmaFrame SigmaFrame.Tensor SigmaCompleteLattice SigmaValuation
open scoped LocaleIntegral ENNReal Topology
namespace CantorSpace.Joint
open LocaleLean.Integration AtZero Filter
open SigmaSublocale (openSub closedSub)
noncomputable section

private theorem match_pair {n : ℕ} (i j : Fin n → Bool) :
    let A := tmul (cell i).elt (cell j).elt
    independent (matching n ⊓ A) = independent (matching n) * copied A := by
  intro A
  by_cases h : i = j
  · subst j
    have le : A ≤ matching n := by
      rw [matching, agree_eq]
      exact Finset.le_sup (f := fun w : Fin n → Bool => tmul (cell w).elt (cell w).elt)
        (Finset.mem_univ i)
    rw [inf_eq_right.mpr le, matching, agree_mass]
    unfold A
    have p : randomValuation (cell i).elt = (2⁻¹ : ℝ≥0∞) ^ n :=
      (randomValuation_map _).trans (prefix_probability i)
    rw [independent_rectangle, copied_rectangle, inf_idem, p]
  have e := (disjoint_cells h).eq_bot
  have z : matching n ⊓ A = ⊥ := by
    rw [matching, show A = tmul _ _ from rfl, tmul_def, ← inf_assoc, same_prefix,
      inf_assoc, ← SigmaFrameHom.map_inf, e, SigmaFrameHom.map_bot, inf_bot_eq]
  rw [z, independent.map_bot]
  unfold A
  rw [copied_rectangle, e, randomValuation.map_bot, mul_zero]

/-- Each stage gives the right price on all bets about the first n pairs. -/
theorem matching_exact : Matches pairReports copied matching := by
  intro n W dec
  apply price_of_cells (pairReports.atTime n) (matching_pos n) _ dec
  intro i
  change (Fin n → Bool) × (Fin n → Bool) at i
  exact match_pair i.1 i.2

/-- A single protocol works on every clopen, even those with no fixed
finite determination time. -/
theorem matching_converges : ClopenLimit independent copied matching :=
  (matching_exact.lower pairReports_generate).clopen matching_pos

/-- Disagreement remains certain at every finite stage, while the
limiting copied law assigns it probability zero. -/
theorem unequal_price :
    (∀ n, price independent unequal (matching n) = 1) ∧ copied unequal = 0 :=
  ⟨fun n => price_full unequal_full (matching_pos n),
    by rw [copied, map_apply, copy_unequal, randomValuation.map_bot]⟩

abbrev JointOpens := (Random.ran independent).Quotient
abbrev jointLaw := Random.quotientValuation independent fitted
abbrev project := SigmaSublocale.Quotient.mkHom (Random.ran independent)

/-- The finite conditional price of every original question is unchanged. -/
theorem projected_price (W : Square) (n : ℕ) :
    price jointLaw (project W) (project (matching n)) = price independent W (matching n) := by
  unfold price
  rw [← project.map_inf]
  rfl

theorem projected_limit (A : Clopen Square) :
    Tendsto (fun n => price jointLaw (project A.elt) (project (matching n))) atTop
      (𝓝 (copied A.elt).toReal) := by
  simp_rw [projected_price]
  exact matching_converges A

/-- No law on the joint random quotient can even give all the
fixed matching-prefix answers probability one. -/
theorem no_projected_law (ρ : SigmaValuation JointOpens) [IsProbabilityValuation ρ] :
    ¬ ∀ k, ρ (project (matching k)) = 1 := by
  intro h
  have z (k : ℕ) : ρ (mismatch k).elt = 0 := by
    have e := ρ.map_sup_of_Disjoint (mismatch k).isCompl'.disjoint
    rw [(mismatch k).isCompl'.sup_eq_top, IsProbabilityValuation.measure_top] at e
    change 1 = ρ (mismatch k).elt + ρ (project (matching k)) at e
    rw [h] at e
    exact (ENNReal.add_left_inj ENNReal.one_ne_top).mp (e.symm.trans (zero_add _).symm)
  have e := ρ.σcontinuous mismatch_mono
  rw [mismatch_cover, IsProbabilityValuation.measure_top] at e
  simp only [z, iSup_const] at e
  exact one_ne_zero e

/-- The contradiction already involves the original prefix tests.
It survives any cofinal approach inside the joint quotient. -/
theorem no_clopen_limit_on_joint {V : ℕ → JointOpens}
    (a : Approach jointLaw (fun n => project (matching n)) V)
    (ρ : SigmaValuation JointOpens) [IsProbabilityValuation ρ] :
    ¬ ClopenLimit jointLaw ρ V := by
  intro lim
  apply no_projected_law ρ
  intro k
  have ev := a.certain (fun _ _ h => project.monotone (agree_anti h)) k
  rw [← ENNReal.toReal_eq_one_iff]
  exact tendsto_nhds_unique (lim ((agree k).map project))
    (tendsto_const_nhds.congr' (ev.mono fun _ e => e.symm))

end
end CantorSpace.Joint
