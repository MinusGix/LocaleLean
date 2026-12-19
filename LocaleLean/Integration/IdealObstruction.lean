/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/

import LocaleLean.Integration.GDeltaObstruction
import LocaleLean.Integration.IdealPromotion

/-! # The obstruction to simultaneous deadlines has no Gδ part

Combine countably many locally available ideals while preserving
countably many dense tests. The result is a closed measurable
subevent which need not itself be an open report.
-/

open scoped ENNReal symmDiff
namespace LocaleLean.Integration.EventTask
open SigmaCompleteLattice SigmaValuation ReportFamily Conditioning TailLaw Search
open SigmaSublocale (IsFitted openSub IsGDelta)
noncomputable section
universe u
variable {X : Type u} [SigmaFrame X] {μ : SigmaValuation X} [IsFiniteValuation μ]
  {fit : IsFitted X} {D A E : Hull μ fit} {Z : SigmaSublocale X}
local notation "H" => Hull μ fit
local notation "J" => embed μ fit
local notation "M" => mass μ fit
local notation "O" => Set.range J
local notation "C" => carrier J

variable [IsRegularσFrame X]

theorem known_cover {P : Set H} (down : IsLowerSet P) (row : D ∈ saturate J P) :
    ∃ W : ℕ → Clopen H, D ≤ σSup (fun i => (W i).elt) ∧
      ∀ i, Known O (W i) ∧ D ⊓ (W i).elt ∈ P := by
  obtain ⟨U, le, good⟩ := row
  have j : J (σSup U) ∈ joins {F | F ∈ twoSided O ∧ D ⊓ F ∈ P} := by
    rw [(J).map_σSup]
    apply joins_join
    intro i
    obtain ⟨V, both, eq⟩ :=
      MeasuredCut.image (faithful μ fit) J (IsRegularσFrame.cozero (U i))
    refine ⟨V, fun n => ⟨both n, down ?_ (good i)⟩, eq⟩
    exact le_inf (inf_le_right.trans ((le_σSup V n).trans eq.le)) inf_le_left
  obtain ⟨f, ok, eq⟩ := j
  have ex (i) : ∃ K : Clopen H, Known O K ∧ K.elt = f i := by
    obtain ⟨h, T, t, c⟩ := (ok i).1
    exact ⟨⟨_, _, c⟩, ⟨h,t⟩, rfl⟩
  choose K both e using ex
  exact ⟨K, by rw [funext e, eq]; exact le, fun i => ⟨both i, by rw [e]; exact (ok i).2⟩⟩

theorem near_decision {P : Order.Ideal H} (row : D ∈ saturate J P) {ε : ℝ} (pos : 0 < ε) :
    ∃ K : Clopen H, Known O K ∧ D ⊓ K.elt ∈ P ∧ (M (D ⊓ K.compl)).toReal < ε := by
  obtain ⟨W, le, good⟩ := known_cover P.lower row
  obtain ⟨n, small⟩ := small_remainder M (fun i => (W i).elt) pos
  refine ⟨_, known_seen ((original fit μ).family fit) (fun i => (good i).1) n, ?_, ?_⟩
  · rw [seen_eq]
    clear small
    induction n with
    | zero => rw [partialSup_zero, inf_bot_eq]; exact P.bot_mem
    | succ n ih =>
      rw [partialSup_succ, inf_sup_left]
      exact Order.Ideal.sup_mem (good n).2 ih
  apply small _ _ (inf_le_left.trans le)
  rw [← seen_eq]
  exact (seen W n).isCompl'.disjoint.mono_right inf_le_right

theorem predicts_for (c : IsCompl A D) {P : Order.Ideal H} (row : D ∈ saturate J P) :
    PredictsFor (Clopen.ofIsCompl c) P.toLowerSet := by
  let a := Clopen.ofIsCompl c
  intro δ pos
  obtain ⟨K, old, cheap⟩ := predict_old a (half_pos pos)
  obtain ⟨L, known, ok, small⟩ := near_decision row (half_pos pos)
  refine ⟨_, old.sup ((original fit μ).family fit) known.neg, ?_,
    P.lower (inf_le_inf_left _ inf_le_right) ok⟩
  have bound : a ∆ (K ⊔ Lᶜ) ≤ (a ∆ K) ⊔ (aᶜ ⊓ Lᶜ) := by
    obtain ⟨l, r⟩ := symmDiff_le_iff.mp (le_refl (a ∆ K))
    refine symmDiff_le_iff.mpr ⟨l.trans (sup_le_sup le_sup_left le_sup_left),
      sup_le (r.trans (sup_le_sup_left le_sup_left _)) ?_⟩
    rw [sup_left_comm, sup_inf_left, sup_compl_eq_top, top_inf_eq]
    exact le_sup_right.trans le_sup_right
  exact (ENNReal.toReal_mono ((M).measure_ne_top _) ((M).mono
    (show (a ∆ (K ⊔ Lᶜ)).elt ≤ (a ∆ K).elt ⊔ (D ⊓ L.compl) from bound))).trans_lt
      (small_sum cheap small)

/-- Uniformize an entire sequence of locally available ideals on
one nonempty closed subevent, preserving the prescribed dense tests. -/
theorem closed_ideal_piece (basis : Certification.HasBasis X) (ne : D ≠ ⊥)
    (f : ℕ → H) (dense : ∀ n, DenseOn J D (f n)) (P : ℕ → Order.Ideal H)
    (row : ∀ n, D ∈ saturate J (P n)) :
    ∃ (U : X) (F : H), IsCompl (J U) F ∧ F ≤ D ∧ F ≠ ⊥ ∧
      (∀ n, F ∈ P n) ∧ ∀ n, DenseOn J F (f n) := by
  obtain ⟨A, c⟩ := (hull_boolean fit).exists_isCompl D
  have room : (M A).toReal < (M ⊤).toReal := by
    rw [ENNReal.toReal_lt_toReal ((M).measure_ne_top _) ((M).measure_ne_top _)]
    refine lt_of_le_of_ne ((M).le_map_top _) fun eq => ne ?_
    have top := faithful μ fit _ _ le_top eq
    exact (inf_top_eq D).symm.trans (top ▸ c.inf_eq_bot)
  obtain ⟨U, F, pair, le, cost, ok⟩ := closed_preserving_for basis f dense c.symm room
    (fun n => (P n).toLowerSet) (fun n => predicts_for c.symm (row n))
  refine ⟨U, F, pair, le, fun e => cost.ne ?_, ok⟩
  have eq := pair.sup_eq_top
  rw [e, sup_bot_eq] at eq
  rw [eq]

/-- Even a nonzero obstruction to common answers cannot contain
the random part of a nonempty countable intersection of opens. -/
theorem ideals_no_gdelta (basis : Certification.HasBasis X)
    (P : ℕ → Order.Ideal H) (row : ∀ n, D ∈ saturate J (P n)) (g : IsGDelta Z)
    (sub : Z ⊓ Random.ran μ ≤ obstruction J (⨅ n, (P n).toLowerSet) D) :
    Z ⊓ Random.ran μ = ⊥ := by
  by_contra nz
  obtain ⟨V, rfl⟩ := g
  have p : ⊥ ∈ ⨅ n, (P n).toLowerSet :=
    LowerSet.mem_iInf_iff.mpr (fun i => (P i).bot_mem)
  obtain ⟨B, le, ne, eq⟩ := same_vanishing (sub.trans (obstruction_le_carrier p)) nz
  obtain ⟨U, F, c, sm, hit, good, dense⟩ := closed_ideal_piece basis ne (fun n => J (V n))
    (fun n => same_vanishing_dense eq (inf_le_left.trans (SigmaSublocale.iInf_le _ n))) P
    (fun n => saturate_lower J (P n).lower le (row n))
  have win : F ∈ ⨅ n, (P n).toLowerSet := LowerSet.mem_iInf_iff.mpr good
  have cover : clearCongr (vanishing J F) ≤ SigmaSublocale.iInf (fun n => openSub (V n)) := by
    apply SigmaSublocale.le_iInf
    exact fun n => (dense n).clear
  have cf := clear_le_carrier F
  have forced := (le_inf cover (cf.trans (eventOf.carrier_le_ran _))).trans
    (sub.trans (obstruction_le win c.symm))
  exact clear_ne_bot J hit (bot_unique ((le_inf
    (forced.trans (carrier.le_open_iff.mpr inf_le_right))
    (cf.trans (carrier.le_closed_iff.mpr c.symm.disjoint))).trans
      (openSub_isCompl_closedSub U).inf_eq_bot.le))

end
end LocaleLean.Integration.EventTask
