/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/

import LocaleLean.Integration.MeasuredCut
import LocaleLean.Integration.LabelCharts

/-! # The old reports of a regular base have a clopen presentation

Null differences may obstruct lifting a decision to a clopen of the
original presentation. Work with the old image throughout.
-/

open scoped ENNReal symmDiff
namespace LocaleLean.Integration.EventTask
open SigmaCompleteLattice SigmaValuation ReportFamily Conditioning TailLaw Search
open SigmaSublocale (IsFitted)
noncomputable section
universe u
variable {X Y B : Type u} [SigmaFrame X] [SigmaFrame Y] [SigmaFrame B]

theorem label_mono {b : X →σ B} {c : Y →σ B} (le : Set.range b ⊆ Set.range c)
    (a : Set ℕ →σ B) : labelReports b a ⊆ labelReports c a := by
  have s := (label_decisions c a).1
  have t : ReportFamily b (labelReports c a) := by
    refine ⟨fun V => ?_, s.inf, s.join⟩
    obtain ⟨W, e⟩ := le (Set.mem_range_self V)
    exact e ▸ s.old W
  exact label_le _ _ t (label_mem c a)

variable {μ : SigmaValuation X} [IsFiniteValuation μ] [IsRegularσFrame X] {fit : IsFitted X}
local notation "H" => Hull μ fit
local notation "J" => embed μ fit
local notation "M" => mass μ fit

theorem regular_image :
    ∃ (Y : Type u) (_ : SigmaFrame Y) (i : Y →σ H),
      ClopenGenerated Y ∧ Set.range i = Set.range J ∧ CoversOutside i M := by
  obtain ⟨Y, _, i, inj, eq⟩ := report_range fit ((original fit μ).family fit)
  refine ⟨Y, _, i, ?_, eq, fun F ε pos => ?_⟩
  · intro V
    obtain ⟨U, h⟩ := eq.le (Set.mem_range_self V)
    have j : i V ∈ joins (twoSided (Set.range i)) := by
      rw [eq, ← h]
      exact MeasuredCut.image (faithful μ fit) J (IsRegularσFrame.cozero U)
    obtain ⟨W, both, cov⟩ := j
    have lift (n) : ∃ C : Clopen Y, i C.elt = W n := by
      obtain ⟨⟨A, e⟩, _, ⟨D, rfl⟩, c⟩ := both n
      exact ⟨⟨A, D, lift_compl inj (e.symm ▸ c)⟩, e⟩
    choose C ok using lift
    exact ⟨C, inj (by rw [i.map_σSup, funext ok, cov])⟩
  obtain ⟨U, top, small⟩ := hull_covers fit F ε pos
  obtain ⟨W, e⟩ := eq.ge (Set.mem_range_self U)
  exact ⟨W, by rw [e, top], by rw [e]; exact small⟩

theorem predict_old (A : Clopen H) {ε : ℝ} (pos : 0 < ε) :
    ∃ K : Clopen H, Known (Set.range J) K ∧ (M (A ∆ K).elt).toReal < ε := by
  obtain ⟨Y, _, i, base, eq, cover⟩ := regular_image (μ := μ) (fit := fit)
  obtain ⟨K, cost⟩ := predict_bit cover base A pos
  rw [← eq]
  exact ⟨_, ⟨Set.mem_range_self K.elt, Set.mem_range_self K.compl⟩, cost⟩

theorem recode_regular (a : Set ℕ →σ H) {ε : ℝ} (pos : 0 < ε) :
    ∃ t, labelReports J t = labelReports J a ∧ mean M t < ENNReal.ofReal ε := by
  obtain ⟨Y, _, i, base, eq, cover⟩ := regular_image (μ := μ) (fit := fit)
  have same (c : Set ℕ →σ H) : labelReports J c = labelReports i c :=
    le_antisymm (label_mono eq.ge c) (label_mono eq.le c)
  obtain ⟨t, e, cost⟩ := (cheap_generator_iff (faithful μ fit) (label_decisions i a).1).mpr
    (large_label_charts cover base a) ε pos
  exact ⟨t, by rw [same t, same a, e], cost⟩

end
end LocaleLean.Integration.EventTask
