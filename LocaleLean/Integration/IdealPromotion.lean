/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/

import LocaleLean.Integration.OverlapTopology
import LocaleLean.Integration.IdealQuestions
import LocaleLean.Integration.LabelCharts

/-! # Common certification after restriction to an arbitrary event

Order ideals encode questions stable under combining finitely many
patches, such as increasing answer menus. The corresponding promotion
law at an event D is exactly the relative increasing-cover property.
Faithful finite Boolean algebras satisfy it on every event.
-/

open scoped ENNReal
namespace LocaleLean.Integration.EventTask
open SigmaCompleteLattice SigmaValuation Conditioning TailLaw ReportFamily
open SigmaSublocale (IsFitted)
noncomputable section
universe u
variable {X B : Type u} [SigmaFrame X] [SigmaFrame B] {b : X →σ B} {D : B}

def IdealPromotionAt (b : X →σ B) (D : B) : Prop :=
  ∀ P : ℕ → Order.Ideal B, (∀ k, D ∈ saturate b (P k)) →
    ∃ W : ℕ → X, D ≤ b (σSup W) ∧ ∀ i k, b (W i) ⊓ D ∈ P k

def IncreasingAt (b : X →σ B) (D : B) : Prop :=
  ∀ U : ℕ → ℕ → X, (∀ k, Monotone (U k)) → (∀ k, D ≤ b (σSup (U k))) →
    ∃ W : ℕ → X, D ≤ b (σSup W) ∧ ∀ i k, ∃ n, b (W i) ⊓ D ≤ b (U k n)

/-- The ideal of events covered at some finite stage. -/
def stages {U : ℕ → X} (b : X →σ B) (mono : Monotone U) : Order.Ideal B where
  carrier := {F | ∃ n, F ≤ b (U n)}
  lower' := by rintro _ _ le ⟨n, h⟩; exact ⟨n, le.trans h⟩
  nonempty' := ⟨⊥, 0, bot_le⟩
  directed' := by
    rintro _ ⟨i, a⟩ _ ⟨j, c⟩
    exact ⟨_, ⟨max i j, le_rfl⟩, a.trans (b.monotone (mono (le_max_left _ _))),
      c.trans (b.monotone (mono (le_max_right _ _)))⟩

theorem idealPromotion_iff : IdealPromotionAt b D ↔ IncreasingAt b D := by
  constructor
  · intro h U mono cov
    apply h (fun k => stages b (mono k))
    exact fun k => ⟨U k, cov k, fun i => ⟨i, inf_le_left⟩⟩
  intro h P rows
  choose U cov good using rows
  have finite (k n) : b (partialSup (U k) n) ⊓ D ∈ P k := by
    induction n with
    | zero => rw [partialSup_zero, b.map_bot, bot_inf_eq]; exact (P k).bot_mem
    | succ n ih =>
      rw [partialSup_succ, b.map_sup, inf_sup_right]
      exact Order.Ideal.sup_mem (good k n) ih
  obtain ⟨W, full, ok⟩ := h (fun k => partialSup (U k)) (fun k => partialSup_mono _) (by
    intro k
    rw [← σSup_eq_σSup_partialSup]
    exact cov k)
  refine ⟨W, full, fun i k => ?_⟩
  obtain ⟨n, le⟩ := ok i k
  exact (P k).lower (le_inf le inf_le_right) (finite k n)

theorem ideal_meets_iff :
    (∀ P : ℕ → Order.Ideal B, taskNucleus b (⨅ i, (P i).toLowerSet) =
      ⨅ i, taskNucleus b (P i).toLowerSet) ↔ ∀ D, IdealPromotionAt b D := by
  constructor
  · intro h D P rows
    have all : D ∈ ⨅ i, taskNucleus b (P i).toLowerSet := by
      exact LowerSet.mem_iInf_iff.mpr rows
    rw [← h] at all
    obtain ⟨W, full, ok⟩ := all
    exact ⟨W, full, fun i k => LowerSet.mem_iInf_iff.mp (ok i) k⟩
  intro h P
  refine le_antisymm (le_iInf fun i => (taskNucleus b).monotone
    (iInf_le (fun k => (P k).toLowerSet) i)) ?_
  intro D d
  obtain ⟨W, cov, ok⟩ := h D P (fun k => LowerSet.mem_iInf_iff.mp d k)
  exact ⟨W, cov, fun i => LowerSet.mem_iInf_iff.mpr (ok i)⟩

/-- The finite-measure argument for weak distributivity. For a
countable list of increasing covers choose one index in each row
with the union of all exceptions as small as desired. -/
theorem almost_common (ν : SigmaValuation B) [IsFiniteValuation ν]
    (bool : ComplementedLattice B)
    {U : ℕ → ℕ → B} (mono : ∀ k, Monotone (U k)) (cov : ∀ k, D ≤ σSup (U k))
    {ε : ℝ} (pos : 0 < ε) :
    ∃ C : Clopen B, (∀ k, ∃ n, C.elt ⊓ D ≤ U k n) ∧ (ν C.compl).toReal < ε := by
  obtain ⟨E, small, ok⟩ := ObservationFiltration.small_union (μ := ν) pos
    (fun k V => ∃ n, D ≤ U k n ⊔ V) (by
      intro k r hr
      obtain ⟨n, low⟩ := small_remainder ν (U k) hr
      obtain ⟨K, c⟩ := bool.exists_isCompl (U k n)
      have sub : partialSup (U k) n ≤ U k n :=
        Finset.sup_le fun i hi => mono k (Nat.le_of_lt (Finset.mem_range.mp hi))
      exact ⟨D ⊓ K, low _ (c.disjoint.mono sub inf_le_right)
        (inf_le_left.trans (cov k)), n, by
        rw [sup_inf_left, c.sup_eq_top, inf_top_eq]; exact le_sup_right⟩)
  obtain ⟨A, c⟩ := bool.exists_isCompl E
  refine ⟨Clopen.ofIsCompl c.symm, fun k => ?_, small⟩
  obtain ⟨V, le, n, large⟩ := ok k
  exact ⟨n, (inf_comm A D).le.trans (c.symm.inf_left_le_of_le_sup_right
    (large.trans (sup_le_sup_left le _)))⟩

/-- In full information a cheap label is enough, even if no answer
at one fixed stage is almost sure. -/
theorem boolean_deadlines {ν : SigmaValuation B} [IsFiniteValuation ν]
    (faith : Random.IsFaithful ν) (bool : ComplementedLattice B)
    {U : ℕ → ℕ → B} (mono : ∀ k, Monotone (U k)) (cov : ∀ k, D ≤ σSup (U k))
    {ε : ℝ} (pos : 0 < ε) :
    ∃ a : Set ℕ →σ B, Search.mean ν a < ENNReal.ofReal ε ∧
      ∀ i k, ∃ n, cells a i ⊓ D ≤ U k n := by
  obtain ⟨C, full, ok, cost⟩ := fast_search faith
    (P := fun A => ∀ k, ∃ n, A.elt ⊓ D ≤ U k n)
    (fun _ h => almost_common ν bool mono cov h) pos
  refine ⟨_, cost, fun i k => ?_⟩
  obtain ⟨n, le⟩ := ok i k
  refine ⟨n, ?_⟩
  rw [cells, Search.firstAnswer_eq]
  exact (inf_le_inf_right D inf_le_left).trans le

theorem boolean_ideal_promotion {ν : SigmaValuation B} [IsFiniteValuation ν]
    (faith : Random.IsFaithful ν) (bool : ComplementedLattice B) (D : B) :
    IdealPromotionAt SigmaFrameHom.id D := by
  rw [idealPromotion_iff]
  intro U mono cov
  obtain ⟨a, _, ok⟩ := boolean_deadlines faith bool mono cov (show (0 : ℝ) < 1 from one_pos)
  exact ⟨cells a, le_top.trans (label_cover a).ge, ok⟩

theorem boolean_ideal_meets {ν : SigmaValuation B} [IsFiniteValuation ν]
    (faith : Random.IsFaithful ν) (bool : ComplementedLattice B) (P : ℕ → Order.Ideal B) :
    taskNucleus SigmaFrameHom.id (⨅ i, (P i).toLowerSet) =
      ⨅ i, taskNucleus SigmaFrameHom.id (P i).toLowerSet :=
  ideal_meets_iff.mpr (boolean_ideal_promotion faith bool) P


/-- At the whole space a faithful presentation gives the ordinary
increasing-cover test on the original σ-frame. -/
theorem increasingAt_top (inj : Function.Injective b) :
    IncreasingAt b ⊤ ↔
      ∀ U : ℕ → ℕ → X, (∀ k, Monotone (U k)) → (∀ k, σSup (U k) = ⊤) →
        Certification.Common (fun k => Certification.Supports (U k)) := by
  have reflects {V W : X} (h : b V ≤ b W) : V ≤ W :=
    inf_eq_left.mp (inj (by rw [b.map_inf, inf_eq_left.mpr h]))
  have full {V : X} (h : ⊤ ≤ b V) : V = ⊤ := inj ((top_unique h).trans b.map_top.symm)
  constructor
  · intro h U mono cov
    obtain ⟨W, c, ok⟩ := h U mono (by intro k; rw [cov k, b.map_top])
    refine ⟨W, full c, fun i k => ?_⟩
    obtain ⟨n, le⟩ := ok i k
    exact ⟨n, reflects ((inf_top_eq _).ge.trans le)⟩
  intro h U mono cov
  obtain ⟨W, c, ok⟩ := h U mono (fun k => full (cov k))
  refine ⟨W, by rw [c, b.map_top], fun i k => ?_⟩
  obtain ⟨n, le⟩ := ok i k
  exact ⟨n, inf_le_left.trans (b.monotone le)⟩

theorem idealPromotion_top_iff (inj : Function.Injective b) (basis : Certification.HasBasis X) :
    IdealPromotionAt b ⊤ ↔ ∃ W : ℕ → X, σSup W = ⊤ ∧
      ∀ i (U : ℕ → X), Monotone U → σSup U = ⊤ → Certification.Supports U (W i) := by
  rw [idealPromotion_iff, increasingAt_top inj, Certification.increasing_iff basis]

end
end LocaleLean.Integration.EventTask
