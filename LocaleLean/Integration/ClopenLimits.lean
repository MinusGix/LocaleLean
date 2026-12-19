/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/

import LocaleLean.Integration.ConditioningAtZero
import LocaleLean.Integration.NullStructure

/-! # Limiting conditional prices on clopens and on opens

A limit law on all opens would have to inherit both the old null sets
and certainty of each new report. These contradict each other at zero.
Clopens alone can have a limit law. Finite observations suffice to
check convergence on all clopens when they generate the opens.
-/

namespace LocaleLean.Integration.Observation
variable {X : Type*} [SigmaFrame X] {μ : SigmaValuation X}

theorem Decides.isComplemented {P : Observation μ} {W : X} (h : P.Decides W) :
    IsComplemented W := by
  classical
  let s := Finset.univ.filter (fun i => Disjoint (P.cell i) W)
  refine ⟨s.sup P.cell, ?_, ?_⟩
  · exact Finset.disjoint_sup_right.mpr fun _ hi => (Finset.mem_filter.mp hi).2.symm
  apply codisjoint_iff.mpr
  apply top_unique
  rw [← P.cover]
  apply Finset.sup_le
  intro i hi
  rcases h i with le | d
  · exact le.trans le_sup_left
  exact (Finset.le_sup (f := P.cell) (show i ∈ s from Finset.mem_filter.mpr ⟨hi, d⟩)).trans
    le_sup_right

end LocaleLean.Integration.Observation

open scoped ENNReal Topology
namespace LocaleLean.Integration.AtZero
open SigmaCompleteLattice SigmaValuation Filter
open SigmaSublocale (openSub IsFitted)
noncomputable section
variable {X : Type*} [SigmaFrame X] {μ : SigmaValuation X} [IsFiniteValuation μ]
  {ν : SigmaValuation X} [IsProbabilityValuation ν] {U V : ℕ → X}

/-- Convergence on every fixed decidable test. -/
def ClopenLimit (μ ν : SigmaValuation X) (V : ℕ → X) : Prop :=
  ∀ A : Clopen X, Tendsto (fun n => price μ A.elt (V n)) atTop (𝓝 (ν A.elt).toReal)

/-- A one-sided approximation on open questions. -/
def LowerPrices (μ ν : SigmaValuation X) (V : ℕ → X) : Prop :=
  ∀ W : X, ∀ t < (ν W).toReal, ∀ᶠ n in atTop, t < price μ W (V n)

/-- No limiting positive bet can already be excluded by an old stage. -/
def Compatible (μ ν : SigmaValuation X) (U : ℕ → X) : Prop :=
  ∀ j W, μ (U j ⊓ W) = 0 → ν W = 0

omit [IsFiniteValuation μ] in
theorem Approach.certain (h : Approach μ U V) (anti : Antitone U) (j : ℕ) :
    ∀ᶠ n in atTop, price μ (U j) (V n) = 1 := by
  filter_upwards [eventually_ge_atTop j] with n hn
  rw [price, inf_eq_left.mpr ((h.inside n).trans (anti hn)), div_self (h.pos n).ne']

theorem price_full {W B : X} (full : μ W = μ ⊤) (pos : 0 < (μ B).toReal) :
    price μ W B = 1 := by
  have e := μ.modular B W
  have a : μ (B ⊔ W) = μ ⊤ :=
    le_antisymm (μ.le_map_top _) (full.ge.trans (μ.mono le_sup_right))
  rw [a, full, add_comm (μ B)] at e
  have eq := WithTop.add_left_cancel (μ.measure_ne_top ⊤) e
  rw [price, ← eq, div_self pos.ne']

/-- No probability σ-valuation can represent all limiting open prices
along an approach to zero, even when the base lacks faithfulness. -/
theorem Approach.no_open_limit (h : Approach μ U V) (fit : IsFitted X) (anti : Antitone U)
    (zero : μ.outerSub (SigmaSublocale.iInf fun n => openSub (U n)) = 0)
    (ν : SigmaValuation X) [IsProbabilityValuation ν] :
    ¬ ∀ W : X, Tendsto (fun n => price μ W (V n)) atTop (𝓝 (ν W).toReal) := by
  intro lim
  have full (W : X) (hw : μ W = μ ⊤) : ν W = ν ⊤ := by
    rw [IsProbabilityValuation.measure_top, ← ENNReal.toReal_eq_one_iff]
    exact tendsto_nhds_unique (lim W) (tendsto_const_nhds.congr'
      (Eventually.of_forall fun n => (price_full hw (h.pos n)).symm))
  have sub := (Random.ran_le_iff_full μ fit ν).mpr full
  have z := (Random.ran_le_iff_null μ fit ν).mp sub _ zero
  have c (j : ℕ) : ν (U j) = 1 := (ENNReal.toReal_eq_one_iff _).mp
    (tendsto_nhds_unique (lim _) (tendsto_const_nhds.congr'
      ((h.certain anti j).mono fun _ e => e.symm)))
  rw [TailLaw.mass_decreasing ν fit anti] at z
  simp only [c, iInf_const] at z
  exact one_ne_zero z

theorem price_mono {A B W : X} (le : A ≤ B) : price μ A W ≤ price μ B W :=
  div_le_div_of_nonneg_right (ENNReal.toReal_mono (μ.measure_ne_top _)
    (μ.mono (inf_le_inf_left _ le))) ENNReal.toReal_nonneg

theorem LowerPrices.clopen (h : LowerPrices μ ν V) (pos : ∀ n, 0 < (μ (V n)).toReal) :
    ClopenLimit μ ν V := by
  intro A
  refine tendsto_order.mpr ⟨h A.elt, fun t ht => ?_⟩
  have e := congrArg ENNReal.toReal (ν.map_sup_of_Disjoint A.isCompl'.disjoint)
  rw [A.isCompl'.sup_eq_top, IsProbabilityValuation.measure_top, ENNReal.toReal_one,
    ENNReal.toReal_add (ν.measure_ne_top _) (ν.measure_ne_top _)] at e
  filter_upwards [h A.compl (1 - t) (by linarith)] with n hn
  linarith [price_add μ A (pos n)]

/-- It suffices to prove the lower bound on questions decidable at a finite stage. -/
theorem lower_of_decided {F : ObservationFiltration μ} (gen : F.Generates)
    (h : ∀ j W, (F.atTime j).Decides W → ∀ t < (ν W).toReal,
      ∀ᶠ n in atTop, t < price μ W (V n)) : LowerPrices μ ν V := by
  intro W t ht
  obtain ⟨A, mono, rfl, dec⟩ := (gen W).approx
  have lim : Tendsto (fun i => (ν (A i)).toReal) atTop (𝓝 (ν (σSup A)).toReal) := by
    apply (ENNReal.tendsto_toReal (ν.measure_ne_top _)).comp
    rw [ν.σcontinuous mono]
    exact tendsto_atTop_iSup (ν.mono.comp mono)
  obtain ⟨i, hi⟩ := (lim.eventually (lt_mem_nhds ht)).exists
  obtain ⟨j, hj⟩ := dec i
  filter_upwards [h j _ hj t hi] with n hn
  exact hn.trans_le (price_mono (le_σSup A i))

theorem ClopenLimit.lower (h : ClopenLimit μ ν V) {F : ObservationFiltration μ}
    (gen : F.Generates) : LowerPrices μ ν V := by
  apply lower_of_decided gen
  intro j W dec t ht
  obtain ⟨B, hb⟩ := dec.isComplemented
  exact (h ⟨W, B, hb⟩).eventually (lt_mem_nhds ht)

omit [IsFiniteValuation μ] in
theorem LowerPrices.compatible (h : LowerPrices μ ν V)
    (a : Approach μ U V) (anti : Antitone U) : Compatible μ ν U := by
  intro j W hw
  by_contra ne
  obtain ⟨n, hn, pos⟩ := ((eventually_ge_atTop j).and
    (h W 0 (ENNReal.toReal_pos ne (ν.measure_ne_top _)))).exists
  have z := le_zero_iff.mp ((μ.mono (inf_le_inf_right W
    ((a.inside n).trans (anti hn)))).trans hw.le)
  rw [price, z, ENNReal.toReal_zero, zero_div] at pos
  exact lt_irrefl _ pos

end
end LocaleLean.Integration.AtZero
