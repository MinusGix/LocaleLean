/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/

import LocaleLean.Integration.DecisionCarriers
import LocaleLean.Integration.SplitBoundary

/-! # Detecting null sublocales by a single decision

On a countably based observer, every nonempty null sublocale of
the random part has nonempty intersection with the overlap of two
opposite answers. One of the answers can have arbitrarily small
mass. Thus single positive extensions test the full join law.
-/

open scoped ENNReal
namespace LocaleLean.Integration.EventTask
open SigmaValuation SigmaCompleteLattice Conditioning ReportFamily TailLaw
open SigmaSublocale (IsFitted)
noncomputable section
universe u
variable {X B : Type u} [SigmaFrame X] [SigmaFrame B]
  {b : X →σ B} {E : B} {a : Set ℕ →σ B}

theorem late_label {W : B} (late : ∀ n, ¬ W ≤ partialSup (cells a) n) (n : ℕ) :
    ∃ k ≥ n, ¬ Disjoint W (cells a k) := by
  by_contra! all
  apply late n
  have full : σSup (cells a) = ⊤ := label_cover a
  rw [← inf_top_eq W, ← full, SigmaFrame.inf_σSup_eq]
  apply σSup_le
  intro i
  rcases lt_or_ge i n with lt | ge
  · exact inf_le_right.trans (le_partialSup _ lt)
  exact (all i ge).le_bot.trans bot_le

theorem split_label (basis : Certification.HasBasis X)
    (late : ∀ V, b V ⊓ E ≠ ⊥ → ∀ n, ¬ b V ⊓ E ≤ partialSup (cells a) n) :
    ∃ s ⊆ Set.Ioi (0 : ℕ), ∀ V, b V ⊓ E ∈ decideEvent (a s) → b V ⊓ E = ⊥ := by
  obtain ⟨U, detect⟩ := basis
  obtain ⟨s, both⟩ := split_indices
    (fun i k => 0 < k ∧ ¬ Disjoint (b (U i) ⊓ E) (cells a k))
    (fun i => b (U i) ⊓ E ≠ ⊥) (by
      intro i nz n
      obtain ⟨k, ge, hit⟩ := late_label (late _ nz) (n+1)
      exact ⟨k, by omega, by omega, hit⟩)
  refine ⟨s ∩ Set.Ioi 0, Set.inter_subset_right, fun V pure => ?_⟩
  by_contra nz
  obtain ⟨i, sub, hit⟩ := basis_hit b detect nz
  obtain ⟨⟨l, inside, pos, yes⟩, ⟨k, out, _, no⟩⟩ := both i hit
  rcases pure with incl | dis
  · apply no
    apply Disjoint.mono_left (sub.trans incl)
    have off : Disjoint (s ∩ Set.Ioi (0 : ℕ)) {k} :=
      Set.disjoint_singleton_right.mpr (fun h => out h.1)
    rw [cells, disjoint_iff, ← a.map_inf, off.eq_bot, a.map_bot]
  exact yes (dis.mono sub (a.monotone (Set.singleton_subset_iff.mpr
    (show l ∈ s ∩ Set.Ioi (0 : ℕ) from ⟨inside, pos⟩))))

variable {μ : SigmaValuation X} [IsFiniteValuation μ] {fit : IsFitted X}
local notation "H" => Hull μ fit
local notation "J" => embed μ fit
local notation "M" => mass μ fit
local notation "C" => carrier J

theorem dense_decision (basis : Certification.HasBasis X) {D : H}
    (non : ∀ V, ¬ IsAtom (J V ⊓ D)) {ε : ℝ} (pos : 0 < ε) :
    ∃ A : H, M A < ENNReal.ofReal ε ∧ ∀ V, J V ⊓ D ∈ decideEvent A → J V ⊓ D = ⊥ := by
  obtain ⟨U, detect⟩ := basis
  have closed := (hull_covers fit).normal_form (faithful μ fit) (complemented μ fit)
  obtain ⟨a, cheap, miss⟩ := SmallParts.label (faithful μ fit) (hull_boolean fit)
    (smallParts_of_no_atom J closed M non U) pos
  obtain ⟨s, sub, good⟩ := split_label (b := J) (E := D) (a := a) ⟨U, detect⟩ (by
    intro V nz n le
    obtain ⟨i, sub, hit⟩ := basis_hit J detect nz
    exact miss i hit n (sub.trans le))
  rw [Search.mean_eq_sum_tails] at cheap
  exact ⟨a s, ((M).mono (a.monotone sub)).trans_lt
    ((le_tsum (fun i => M (a (Set.Ioi i))) 0).trans_lt cheap), good⟩

/-- A feasible task which fails even with priorities contains a
restriction without any relatively open atom. -/
theorem failed_piece {P : LowerSet H} {D : H} (p : ⊥ ∈ P)
    (good : D ∈ taskNucleus (SigmaFrameHom.id : H →σ H) P)
    (bad : D ∉ resolution J P) :
    ∃ E ≤ D, E ≠ ⊥ ∧ (∀ V, ¬ IsAtom (J V ⊓ E)) ∧
      clearCongr (vanishing J E) ≤ obstruction J P D := by
  obtain ⟨E, sub, nz, fail⟩ : ∃ E ≤ D, E ≠ ⊥ ∧ ∀ V, J V ⊓ E ∈ P → J V ⊓ E = ⊥ := by
    by_contra! all
    refine bad ⟨p, fun F le ne => ?_⟩
    obtain ⟨V, m, hit⟩ := all F le ne
    exact ⟨V, hit, m⟩
  refine ⟨E, sub, nz, fun V atom => ?_, clear_le_obstruction sub fail⟩
  obtain ⟨A, le, ne, ok⟩ :=
    (full_iff_pieces (faithful μ fit) (hull_boolean fit) p).mp good _
      (inf_le_right.trans sub) atom.1
  have eq := le.eq_or_lt.resolve_right (fun lt => ne (atom.2 _ lt))
  exact atom.1 (fail V (eq ▸ ok))

/-- Every nonempty null sublocale in the random part meets the overlap
of some opposite carriers, even with a prescribed positive mass budget
for the first answer. -/
theorem detect_null (basis : Certification.HasBasis X) {Z : SigmaSublocale X}
    (le : Z ≤ Random.ran μ) (zero : μ.outerSub Z = 0) (ne : Z ≠ ⊥) {ε : ℝ} (pos : 0 < ε) :
    ∃ A K : H, IsCompl A K ∧ M A < ENNReal.ofReal ε ∧ Z ⊓ (C A ⊓ C K) ≠ ⊥ := by
  have eq := obstruction_avoids fit (hull_boolean fit)
    (show Z ≤ C ⊤ from le.trans eventOf.carrier_top.ge)
  have good := (full_iff_null (D := ⊤) (fit := fit) (P := avoids J Z) zero_avoids).mpr
    (by rw [eq, zero])
  have bad : ⊤ ∉ resolution J (avoids J Z) := fun h =>
    ne (eq.symm.trans ((resolution_iff_empty (faithful μ fit) (hull_boolean fit) zero_avoids).mp h))
  obtain ⟨E, sub, nz, no, part⟩ := failed_piece zero_avoids good bad
  obtain ⟨A, cheap, hit⟩ := dense_decision basis no pos
  obtain ⟨K, c⟩ := (hull_boolean fit).exists_isCompl A
  have both := clear_le_obstruction sub hit
  rw [obstruction_decide c, top_inf_eq, top_inf_eq] at both
  exact ⟨A, K, c, cheap, fun e =>
    clear_ne_bot J nz (bot_unique ((le_inf (part.trans eq.le) both).trans e.le))⟩

theorem no_null_inside_iff (basis : Certification.HasBasis X) {Z : SigmaSublocale X}
    (le : Z ≤ Random.ran μ) {ε : ℝ} (pos : 0 < ε) :
    (∀ Y ≤ Z, μ.outerSub Y = 0 → Y = ⊥) ↔
      ∀ A K : H, IsCompl A K → M A < ENNReal.ofReal ε → Z ⊓ (C A ⊓ C K) = ⊥ := by
  refine ⟨fun h A K c _ => h _ inf_le_left ?_, fun h Y sub zero => ?_⟩
  · exact bot_unique ((μ.outerSub_mono inf_le_right).trans (eventOf.overlap_null c.disjoint).le)
  by_contra ne
  obtain ⟨A, K, c, small, nz⟩ := detect_null (fit := fit) basis (sub.trans le) zero ne pos
  exact nz (bot_unique ((inf_le_inf_right _ sub).trans (h A K c small).le))

theorem all_positive_iff (basis : Certification.HasBasis X) {ε : ℝ} (pos : 0 < ε) :
    (∀ A : H, M A < ENNReal.ofReal ε → Refinement μ fit (SimpleExtension.reports J A)) ↔
      FullPieces J := by
  rw [fullPieces_iff_no_null]
  constructor
  · intro all Z le zero
    by_contra ne
    obtain ⟨A, K, c, small, nz⟩ := detect_null (fit := fit) basis le zero ne pos
    exact nz (by rw [((fitted_iff_disjoint c).mp (all _ small)).eq_bot, inf_bot_eq])
  intro h A _
  obtain ⟨K, c⟩ := (hull_boolean fit).exists_isCompl A
  exact (fitted_iff_disjoint c).mpr (disjoint_iff.mpr
    (h _ (inf_le_left.trans (eventOf.carrier_le_ran _)) (eventOf.overlap_null c.disjoint)))

/-- If complementary carriers overlap, the interval of priority tasks
is already nontrivial at a null sublocale. No basis is needed. -/
theorem overlap_interval {A K : H} (c : IsCompl A K) (ne : C A ⊓ C K ≠ ⊥) :
    avoids J (C A ⊓ C K) < outside J (C A ⊓ C K) := by
  refine lt_of_le_not_ge (avoids_le_outside (hull_boolean fit)
    (inf_le_left.trans (carrier.mono le_top))) fun sub => ?_
  have d : Disjoint (C A) (C A ⊓ C K) := sub ((mem_outside c).mpr inf_le_right)
  exact ne (d.symm.eq_bot_of_le inf_le_left)

theorem unique_null_iff :
    (∀ Z ≤ Random.ran μ, μ.outerSub Z = 0 → avoids J Z = outside J Z) ↔
    (∀ Z ≤ Random.ran μ, avoids J Z = outside J Z) := by
  refine ⟨fun h => unique_obstructions_iff.mpr fun A => ?_, fun h Z le _ => h Z le⟩
  obtain ⟨K, c⟩ := (hull_boolean fit).exists_isCompl A
  apply (fitted_iff_disjoint c).mpr
  rw [disjoint_iff]
  by_contra ne
  exact (overlap_interval c ne).ne (h _ (inf_le_left.trans (eventOf.carrier_le_ran _))
    (eventOf.overlap_null c.disjoint))

theorem unique_null_iff_fullPieces (basis : Certification.HasBasis X) :
    (∀ Z ≤ Random.ran μ, μ.outerSub Z = 0 → avoids J Z = outside J Z) ↔ FullPieces J := by
  rw [unique_null_iff, unique_obstructions_iff]
  refine ⟨fun h => (all_positive_iff basis zero_lt_one).mp fun A _ => h A, fun h A => ?_⟩
  obtain ⟨K, c⟩ := (hull_boolean fit).exists_isCompl A
  exact (fitted_iff_disjoint c).mpr (disjoint_iff.mpr
    (fullPieces_iff_no_null.mp h _ (inf_le_left.trans (eventOf.carrier_le_ran _))
      (eventOf.overlap_null c.disjoint)))

/-- Restrict the detection theorem to the part outside any proposed
upper bound. Thus the intersections with rare overlaps recover Z. -/
theorem join_decisions (basis : Certification.HasBasis X) {Z : SigmaSublocale X}
    (le : Z ≤ Random.ran μ) (zero : μ.outerSub Z = 0) {ε : ℝ} (pos : 0 < ε) :
    sSup {Y | ∃ A K : H, IsCompl A K ∧ M A < ENNReal.ofReal ε ∧
      Y = Z ⊓ (C A ⊓ C K)} = Z := by
  apply le_antisymm
  · apply sSup_le
    rintro _ ⟨_, _, _, _, rfl⟩
    exact inf_le_left
  apply fit
  intro U upper
  apply (openSub_isCompl_closedSub U).le_left_iff.mpr
  rw [disjoint_iff]
  by_contra ne
  obtain ⟨A, K, c, cheap, hit⟩ := detect_null (fit := fit) basis (inf_le_left.trans le)
    (bot_unique ((μ.outerSub_mono inf_le_left).trans zero.le)) ne pos
  have sub : Z ⊓ (C A ⊓ C K) ≤ SigmaSublocale.openSub U := by
    apply le_trans _ upper
    exact le_sSup ⟨A, K, c, cheap, rfl⟩
  apply hit
  rw [inf_right_comm]
  exact ((openSub_isCompl_closedSub U).disjoint.mono_left sub).eq_bot

end
end LocaleLean.Integration.EventTask
