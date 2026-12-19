/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/

import LocaleLean.Integration.ClopenLimits

/-! # Choosing an open of prescribed mass between two opens

A finite partition into arbitrarily small cells allows us to increase
the mass without overshooting the target. Iterating and taking a
countable join gives the exact price, even with an open lower constraint.
-/

open scoped ENNReal Topology
namespace LocaleLean.Integration.AtZero
open SigmaCompleteLattice SigmaValuation Filter
open SigmaSublocale (openSub IsFitted)
noncomputable section
variable {X : Type*} [SigmaFrame X] {μ : SigmaValuation X} [IsFiniteValuation μ]
  {ν : SigmaValuation X} [IsProbabilityValuation ν] {U V : ℕ → X}

/-- Arbitrarily fine finite partitions in the sense of mass.
The partitions need not be the ones used by the observer. -/
def SmallCells (μ : SigmaValuation X) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ P : Observation μ, ∀ i, P.weight i ≤ ε

theorem mass_sup_le (μ : SigmaValuation X) [IsFiniteValuation μ] (A B : X) :
    (μ (A ⊔ B)).toReal ≤ (μ A).toReal + (μ B).toReal := by
  rw [← ENNReal.toReal_add (μ.measure_ne_top _) (μ.measure_ne_top _)]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
    ⟨μ.measure_ne_top _, μ.measure_ne_top _⟩) (μ.map_sup _ _)

private theorem step (small : SmallCells μ) {R B : X} (le : B ≤ R)
    {t ε : ℝ} (lo : (μ B).toReal ≤ t) (hi : t ≤ (μ R).toReal) (pos : 0 < ε) :
    ∃ E, B ≤ E ∧ E ≤ R ∧ (μ E).toReal ≤ t ∧ t ≤ (μ E).toReal + ε := by
  classical
  obtain ⟨P, hp⟩ := small ε pos
  let D (s : Finset P.Index) := B ⊔ (R ⊓ s.sup P.cell)
  have sub (s : Finset P.Index) : D s ≤ R := sup_le le inf_le_left
  have aux (s : Finset P.Index) (h : t ≤ (μ (D s)).toReal) :
      ∃ E, B ≤ E ∧ E ≤ R ∧ (μ E).toReal ≤ t ∧ t ≤ (μ E).toReal + ε := by
    induction s using Finset.induction_on with
    | empty =>
      have lt : t ≤ (μ B).toReal := by simpa [D] using h
      exact ⟨B, le_rfl, le, lo, lt.trans (le_add_of_nonneg_right pos.le)⟩
    | @insert i s _ ih =>
      rcases le_total t (μ (D s)).toReal with a | a
      · exact ih a
      refine ⟨D s, le_sup_left, sub _, a, h.trans ?_⟩
      have e : D (insert i s) ≤ D s ⊔ P.cell i := by
        unfold D
        rw [Finset.sup_insert, inf_sup_left]
        exact sup_le (le_sup_left.trans le_sup_left) (sup_le (inf_le_right.trans le_sup_right)
          (le_sup_right.trans le_sup_left))
      exact (ENNReal.toReal_mono (μ.measure_ne_top _) (μ.mono e)).trans
        ((mass_sup_le μ _ _).trans (add_le_add le_rfl (hp i)))
  apply aux Finset.univ
  rwa [show D Finset.univ = R by unfold D; rw [P.cover, inf_top_eq, sup_eq_right.mpr le]]

/-- Prescribe a price exactly, keeping B and staying inside R. -/
theorem SmallCells.between (small : SmallCells μ) {R B : X} (le : B ≤ R)
    {t : ℝ} (lo : (μ B).toReal ≤ t) (hi : t ≤ (μ R).toReal) :
    ∃ E, B ≤ E ∧ E ≤ R ∧ (μ E).toReal = t := by
  let S := {A : X // A ≤ R ∧ (μ A).toReal ≤ t}
  have more (n : ℕ) (A : S) :
      ∃ C : S, A.val ≤ C.val ∧ t ≤ (μ C.val).toReal + 1 / (n + 1 : ℝ) := by
    obtain ⟨E, h, s, cost, gap⟩ :=
      step small A.property.1 A.property.2 hi (show 0 < 1 / (n + 1 : ℝ) by positivity)
    exact ⟨⟨E, s, cost⟩, h, gap⟩
  choose next spec using more
  let D : ℕ → S := Nat.rec ⟨B, le, lo⟩ next
  let A (n : ℕ) := (D n).val
  have mono : Monotone A := monotone_nat_of_le_succ fun n => (spec n (D n)).1
  have tend : Tendsto (fun n => (μ (A n)).toReal) atTop (𝓝 (μ (σSup A)).toReal) := by
    apply (ENNReal.tendsto_toReal (μ.measure_ne_top _)).comp
    rw [μ.σcontinuous mono]
    exact tendsto_atTop_iSup (μ.mono.comp mono)
  refine ⟨σSup A, le_σSup A 0, σSup_le _ _ (fun i => (D i).property.1),
    le_antisymm (le_of_tendsto' tend (fun i => (D i).property.2)) ?_⟩
  have lim := (tendsto_const_nhds (x := (μ (σSup A)).toReal)).add
    tendsto_one_div_add_atTop_nhds_zero_nat
  rw [add_zero] at lim
  exact ge_of_tendsto' lim fun i => (spec i (D i)).2.trans
    (add_le_add (ENNReal.toReal_mono (μ.measure_ne_top _) (μ.mono (le_σSup A (i+1)))) le_rfl)

omit [IsFiniteValuation μ] in
/-- Splitting a real mass over a finite partition, also for a different law. -/
theorem sum_cell_mass (P : Observation μ) (ρ : SigmaValuation X) [IsFiniteValuation ρ] (W : X) :
    ∑ i, (ρ (W ⊓ P.cell i)).toReal = (ρ W).toReal := by
  rw [← ENNReal.toReal_sum (fun _ _ => ρ.measure_ne_top _)]
  apply congrArg ENNReal.toReal
  simpa only [restrict_apply, inf_top_eq] using P.sum_mass (ρ.restrict W)

end
end LocaleLean.Integration.AtZero
