/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/

import LocaleLean.Integration.RemovalOrder
import LocaleLean.Integration.DecisionCore

/-! # Using a refinement only inside one old open

Intersect the new reports with the reports revealing everything
inside the region. This is the least family retaining every reading
there. On a cozero region this family is fitted. Its action on
sublocale removal can be computed exactly.
-/

namespace LocaleLean.Integration
open SigmaValuation SigmaCompleteLattice Conditioning ReportFamily TailLaw
open SigmaSublocale (IsFitted openSub)
noncomputable section
universe u

theorem ReportFamily.inter {X B : Type u} [SigmaFrame X] [SigmaFrame B]
    {b : X →σ B} {S T : Set B} (s : ReportFamily b S) (t : ReportFamily b T) :
    ReportFamily b (S ∩ T) :=
  ⟨fun V => ⟨s.old V, t.old V⟩, fun a d => ⟨s.inf a.1 d.1, t.inf a.2 d.2⟩,
    fun _ h => ⟨s.join _ (fun i => (h i).1), t.join _ (fun i => (h i).2)⟩⟩

namespace EventTask
variable {X : Type u} [SigmaFrame X] {μ : SigmaValuation X} [IsFiniteValuation μ]
  {fit : IsFitted X} {S T : Set (Hull μ fit)} {U V : X} {Z : SigmaSublocale X}
local notation "H" => Hull μ fit
local notation "J" => embed μ fit
local notation "I" => oldInterior μ fit

def localize (S : Set H) (U : X) : Set H := S ∩ (reveal (J U)).val

theorem localize_family (s : ReportFamily J S) : ReportFamily J (localize S U) :=
  s.inter ((reveal _).property.family fit)

theorem localize_inf (s : ReportFamily J S) {A : H} (a : A ∈ S) :
    A ⊓ J U ∈ localize S U :=
  ⟨s.inf a (s.old _), mem_reveal inf_le_right⟩

theorem localize_le_iff (s : ReportFamily J S) (t : ReportFamily J T) :
    localize S U ⊆ T ↔ ∀ A ∈ S, A ⊓ J U ∈ T := by
  refine ⟨fun h _ a => h (localize_inf s a), ?_⟩
  rintro h A ⟨a, r⟩
  have e : (I).box A ⊔ (A ⊓ J U) = A := by
    rw [sup_inf_left, sup_eq_right.mpr ((I).le A), inf_eq_left.mpr (reveal_iff.mp r)]
  exact e ▸ t.sup (old_mem t A) (h A a)

theorem localize_trace : localize S U ⊆ RestrictTrace μ fit S (J U) := by
  rintro A ⟨a, r⟩
  obtain ⟨V, e⟩ := old_report A
  refine ⟨a, V, ?_⟩
  rw [e]
  exact le_antisymm (sup_le (reveal_iff.mp r) le_sup_right) (sup_le_sup_right ((I).le A) _)

theorem localize_refinement (s : Refinement μ fit S) (cz : IsCozero U) :
    Refinement μ fit (localize S U) := by
  have a := s.family fit
  have t := localize_family (U := U) a
  apply Refinement.of_separates fit t
  intro A B h _ out
  by_cases le : A ⊓ J U ≤ B
  · have missed : ¬ (I).box A ≤ B := by
      intro l
      apply out
      rw [← inf_eq_left.mpr (reveal_iff.mp h.2), inf_sup_left]
      exact sup_le (inf_le_right.trans l) le
    obtain ⟨C, D, c, d, top, live, cap⟩ :=
      (original fit μ).separatesAt fit (old_report A) B missed
    obtain ⟨V, rfl⟩ := c
    obtain ⟨L, rfl⟩ := d
    exact ⟨_, _, t.old V, t.old L,
      top_unique (top.ge.trans (sup_le_sup_right ((I).le A) _)), live, cap⟩
  obtain ⟨W, below, eq⟩ := cz
  obtain ⟨i, hit⟩ : ∃ i, ¬ A ⊓ J (W i) ≤ B := by
    by_contra! all
    apply le
    rw [eq, (J).map_σSup, SigmaFrame.inf_σSup_eq]
    exact σSup_le _ _ all
  have rb := (below i).ratherBelow
  obtain ⟨K, dis, cov⟩ := rb
  obtain ⟨C, D, c, d, top, live, cap⟩ :=
    s.separatesAt fit (a.inf h.1 (a.old (W i))) B hit
  have du : D ⊓ J (W i) ∈ localize S U :=
    ⟨a.inf d (a.old _), mem_reveal (inf_le_right.trans ((J).monotone
      (RatherBelow.le_of_distrib (show RatherBelow _ _ from ⟨K, dis, cov⟩))))⟩
  refine ⟨(C ⊓ J U) ⊔ J K, _, t.sup (localize_inf a c) (t.old _), du, ?_, ?_, ?_⟩
  · have full : J U ⊔ J K = ⊤ := by rw [← (J).map_sup, cov, (J).map_top]
    rw [sup_inf_right, full, inf_top_eq, ← sup_assoc]
    exact top_unique (top.ge.trans ((sup_le_sup_right inf_le_left _).trans le_sup_left))
  · intro l
    apply live
    rw [← inf_top_eq D, ← top, inf_sup_left]
    exact sup_le ((inf_le_inf_left D inf_le_right).trans l) cap
  rw [inf_sup_left, inf_assoc D (J (W i)) (J K), ← (J).map_inf, dis,
    (J).map_bot, inf_bot_eq, sup_bot_eq]
  exact (inf_le_inf inf_le_left inf_le_left).trans cap

theorem localize_removes (s : ReportFamily J S) :
    Removes J Z (localize S U) ↔
      Removes J Z S ∧ Z ⊓ Random.ran μ ≤ openSub U := by
  obtain ⟨K, c⟩ := complemented μ fit U
  constructor
  · intro h
    have chart : K ∈ charts J (localize S U) := by
      intro F m
      obtain ⟨V, eq⟩ := (localize_trace m).2
      exact ⟨V, by
        have e := congrArg (fun A => A ⊓ K) eq
        simpa only [inf_sup_right, c.inf_eq_bot, sup_bot_eq] using e⟩
    have off : Disjoint (carrier J K) Z :=
      h.charts_le (faithful μ fit) (hull_boolean fit) fit chart
    rw [eventOf.closed_carrier c] at off
    refine ⟨h.mono (fun _ m => m.1), (closedSub_isCompl_openSub U).disjoint_left_iff.mp ?_⟩
    rw [disjoint_iff, inf_comm Z, inf_comm _ (SigmaSublocale.closedSub U), ← inf_assoc]
    exact off.eq_bot
  rintro ⟨h, le⟩ E ne
  by_cases zero : E ⊓ J U = ⊥
  · have small : E ≤ K := c.disjoint_left_iff.mp (disjoint_iff.mpr zero)
    have off : K ∈ avoids J Z := by
      change Disjoint (carrier J K) Z
      rw [eventOf.closed_carrier c, disjoint_iff, inf_assoc, inf_comm _ Z]
      exact ((closedSub_isCompl_openSub U).disjoint.mono_right le).eq_bot
    rw [← refute_resolution (faithful μ fit) (hull_boolean fit) fit] at off
    obtain ⟨V, ok⟩ := off.2 E small ne
    exact ⟨_, (localize_family s).old V, ok⟩
  obtain ⟨F, f, hit, ok⟩ := h _ zero
  exact ⟨_, localize_inf s f, by rw [inf_assoc, inf_comm (J U) E]; exact ⟨hit, ok⟩⟩

theorem localize_exact (s : ReportFamily J S) (h : RemovesExactly J Z S)
    (cover : Z ≤ openSub U) : RemovesExactly J Z (localize S U) := by
  intro Y
  rw [localize_removes s, h]
  exact and_iff_left_of_imp fun sub => inf_le_left.trans (sub.trans cover)

/-- Restricting to a union of old clopens preserves generation
by decisions. -/
theorem localize_decisions (base : ClopenGenerated X) (h : DecisionGenerated J S) :
    DecisionGenerated J (localize S U) := by
  have s := h.1
  have t := localize_family (U := U) s
  have d := decisionCore_family J (localize S U)
  refine ⟨t, (localize_le_iff s d).mpr fun A a => ?_⟩
  have m := h.2 a
  rw [decisionCore_eq_joins base s] at m
  obtain ⟨W, good, rfl⟩ := m
  obtain ⟨L, eq⟩ := base U
  rw [SigmaFrame.σSup_inf_eq]
  apply d.join
  intro i
  obtain ⟨yes, V, no, c⟩ := good i
  have expanded : J U = σSup (fun k => J (L k).elt) := by
    rw [← eq, (J).map_σSup]
  rw [expanded, SigmaFrame.inf_σSup_eq]
  apply d.join
  intro k
  have sub : J (L k).elt ≤ J U := (J).monotone ((le_σSup _ k).trans eq.le)
  have pair : IsCompl (J (L k).elt) (J (L k).compl) := ((L k).map J).isCompl'
  refine decisionCore_mem J _ ⟨s.inf yes (s.old _), mem_reveal (inf_le_right.trans sub)⟩
    (t.sup (localize_inf s no) (t.old (L k).compl)) ?_
  have e : V ⊓ J U ⊔ J (L k).compl = V ⊔ J (L k).compl := by
    rw [sup_inf_right, top_unique (pair.sup_eq_top.ge.trans (sup_le_sup_right sub _)), inf_top_eq]
  rw [e]
  exact c.inf_sup pair

theorem localize_excludes [IsRegularσFrame X] (basis : Certification.HasBasis X)
    (null : μ.outerSub Z = 0) {F : H} (fresh : F ∉ Set.range J) :
    ∃ U, Z ≤ openSub U ∧ F ∉ localize S U := by
  obtain ⟨U, cover, out⟩ := trace_away basis null fresh
  refine ⟨U, cover, fun m => ?_⟩
  obtain ⟨V, e⟩ := (localize_trace m).2
  exact out V e

theorem localize_strict [IsRegularσFrame X] (basis : Certification.HasBasis X)
    (null : μ.outerSub Z = 0) (live : ¬ Disjoint (Random.ran μ) Z) (h : Removes J Z S) :
    ∃ U, Z ≤ openSub U ∧ localize S U ⊂ S := by
  obtain ⟨F, f, fresh⟩ := Set.not_subset.mp (show ¬ S ⊆ Set.range J from
    fun le => live (original_removes.mp (h.mono le)))
  obtain ⟨U, cov, out⟩ := localize_excludes (S := S) basis null fresh
  exact ⟨U, cov, (Set.ssubset_iff_of_subset Set.inter_subset_left).mpr ⟨_, f, out⟩⟩

end EventTask
end
end LocaleLean.Integration
