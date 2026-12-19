/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/

import LocaleLean.Integration.TargetPrices

/-! # Exactly which countably additive laws can be imitated at zero?

Every positive open of the target must have positive overlap with each
old report. Under the small-cell and generation hypotheses that one
condition suffices. Matching every finite price exactly has a second
requirement concerning observable cells of target price zero.
-/

open scoped ENNReal Topology
namespace LocaleLean.Integration.AtZero
open SigmaCompleteLattice SigmaValuation Filter
open SigmaSublocale (openSub IsFitted)
noncomputable section
variable {X : Type*} [SigmaFrame X] {μ : SigmaValuation X} [IsFiniteValuation μ]
  {ν : SigmaValuation X} [IsProbabilityValuation ν] {U V : ℕ → X}

variable {F : ObservationFiltration μ}

theorem Matches.lower (h : Matches F ν V) (gen : F.Generates) :
    LowerPrices μ ν V := by
  apply lower_of_decided gen
  intro m W hw t ht
  filter_upwards [eventually_ge_atTop m] with n hn
  rwa [h n W (hw.mono (F.refine hn))]

omit [IsProbabilityValuation ν] in
theorem Matches.excludes (h : Matches F ν V) (a : Approach μ U V) :
    ExcludesZeros F ν U := by
  intro m i z
  obtain ⟨k, hk⟩ := a.contains m
  have val := h m _ ((F.atTime m).self_refines.decides i)
  rw [price, z, ENNReal.toReal_zero, div_eq_zero_iff] at val
  have eq := (ENNReal.toReal_eq_zero_iff _).mp (val.resolve_right (a.pos m).ne')
  exact ⟨k, le_zero_iff.mp ((μ.mono (inf_le_inf_right _ hk)).trans
    (eq.resolve_right (μ.measure_ne_top _)).le)⟩

theorem Compatible.limit (h : Compatible μ ν U) (fit : IsFitted X)
    (small : SmallCells μ) (gen : F.Generates) (anti : Antitone U)
    (zero : μ.outerSub (SigmaSublocale.iInf fun n => openSub (U n)) = 0) :
    ∃ V, Approach μ U V ∧ ClopenLimit μ ν V ∧ (ExcludesZeros F ν U → Matches F ν V) := by
  let r (n : ℕ) : ℝ := 1 / (n + 1 : ℝ)
  obtain ⟨V, a, bounds, ex⟩ :=
    h.finite_prices fit small anti zero F (show ∀ n, 0 < r n by intro n; unfold r; positivity)
  refine ⟨V, a, LowerPrices.clopen ?_ a.pos, ex⟩
  apply lower_of_decided gen
  intro m W hw t ht
  have denom : Tendsto (fun n => 1 + r n) atTop (𝓝 (1 : ℝ)) := by
    simpa [r] using (tendsto_const_nhds (x := (1 : ℝ))).add
      tendsto_one_div_add_atTop_nhds_zero_nat
  have lim := (tendsto_const_nhds (x := (ν W).toReal)).div denom one_ne_zero
  rw [div_one] at lim
  filter_upwards [eventually_ge_atTop m, lim.eventually (lt_mem_nhds ht)] with n hn lb
  exact lb.trans_le (bounds n W (hw.mono (F.refine hn)))

/-- The exact test for approximating a σ-law on all fixed clopens,
including ones with no fixed finite time of decision. -/
theorem clopen_limit_iff (fit : IsFitted X) (small : SmallCells μ)
    (gen : F.Generates) (anti : Antitone U)
    (zero : μ.outerSub (SigmaSublocale.iInf fun n => openSub (U n)) = 0) :
    (∃ V, Approach μ U V ∧ ClopenLimit μ ν V) ↔ Compatible μ ν U := by
  constructor
  · rintro ⟨_, a, c⟩
    exact (c.lower gen).compatible a anti
  intro h
  obtain ⟨V, a, c, _⟩ := h.limit fit small gen anti zero
  exact ⟨V, a, c⟩

/-- The exact test when the prices of all finite reports must already
be right as soon as they are decidable. -/
theorem matches_iff (fit : IsFitted X) (small : SmallCells μ)
    (gen : F.Generates) (anti : Antitone U)
    (zero : μ.outerSub (SigmaSublocale.iInf fun n => openSub (U n)) = 0) :
    (∃ V, Approach μ U V ∧ Matches F ν V) ↔ Compatible μ ν U ∧ ExcludesZeros F ν U := by
  constructor
  · rintro ⟨_, a, h⟩
    exact ⟨(h.lower gen).compatible a anti, h.excludes a⟩
  rintro ⟨h, ex⟩
  obtain ⟨V, a, _, yes⟩ := h.limit fit small gen anti zero
  exact ⟨V, a, yes ex⟩

end
end LocaleLean.Integration.AtZero
