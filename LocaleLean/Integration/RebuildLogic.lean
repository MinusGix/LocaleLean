/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.LogicRecognition

/-! # Reconstructing a report logic from a task nucleus

Reconstruction is monotone and idempotent. It can move in either
direction. On joins of observer logics it exactly computes the logic
of the observer join. On meets a final separation test is needed.
-/

namespace LocaleLean.Integration.EventTask
open SigmaValuation SigmaCompleteLattice Conditioning TailLaw ReportFamily
open SigmaSublocale (IsFitted)
noncomputable section
universe u
variable {X : Type u} [SigmaFrame X] {μ : SigmaValuation X} [IsFiniteValuation μ]
  {fit : IsFitted X}
local notation "H" => Hull μ fit
local notation "J" => embed μ fit

variable {n m : Nucleus (LowerSet (Hull μ fit))}

/-- Generate a report family from the binary outcomes, and take its
relative cover nucleus. Separation has not been imposed. -/
def rebuild (fit : IsFitted X) (n : Nucleus (LowerSet (Hull μ fit))) :
    Nucleus (LowerSet (Hull μ fit)) :=
  taskNucleus (family_interior fit
    (generated_family (embed μ fit) (candidates fit n))).choose.incl

theorem rebuild_eq {Y : Type u} [SigmaFrame Y] (t : Y →σ H)
    (e : Set.range t = generated J (candidates fit n)) :
    rebuild fit n = taskNucleus t := by
  apply nucleus_eq
  rw [e]
  let h := family_interior fit (generated_family J (candidates fit n))
  ext A
  exact ⟨by rintro ⟨V, rfl⟩; exact (h.choose_spec _).mp V.property,
    fun a => ⟨⟨A, (h.choose_spec _).mpr a⟩, rfl⟩⟩

theorem candidates_rebuild :
    candidates fit (rebuild fit n) = generated J (candidates fit n) := by
  obtain ⟨_, _, t, _, e⟩ := report_range fit (generated_family J (candidates fit n))
  rw [rebuild_eq t e, candidates_range t, e]
  rw [e]
  rintro _ ⟨U, rfl⟩
  exact (generated_family _ _).old U

theorem rebuild_mono (le : n ≤ m) : rebuild fit n ≤ rebuild fit m := by
  obtain ⟨_, _, t, _, e⟩ := report_range fit (generated_family J (candidates fit n))
  obtain ⟨_, _, s, _, h⟩ := report_range fit (generated_family J (candidates fit m))
  rw [rebuild_eq t e, rebuild_eq s h]
  apply nucleus_le
  rw [e, h]
  exact generated_le (generated_family _ _)
    ((candidates_mono le).trans (subset_generated _ _))

theorem rebuild_idempotent : rebuild fit (rebuild fit n) = rebuild fit n := by
  have eq : generated J (candidates fit (rebuild fit n)) = generated J (candidates fit n) := by
    rw [candidates_rebuild]
    exact le_antisymm (generated_le (generated_family _ _) Set.Subset.rfl)
      (subset_generated _ _)
  obtain ⟨_, _, t, _, e⟩ := report_range fit (generated_family J (candidates fit n))
  exact (rebuild_eq t (e.trans eq.symm)).trans (rebuild_eq t e).symm

theorem rebuild_logic (S : Observer μ fit) : rebuild fit (logic S) = logic S := by
  obtain ⟨_, _, t, _, e⟩ := report_range fit (S.property.family fit)
  refine (rebuild_eq t ?_).trans (logic_eq S t e).symm
  rw [candidates_logic, e]
  exact le_antisymm (subset_generated _ _)
    (generated_le (S.property.family fit) Set.Subset.rfl)

theorem candidate_cover (old : taskNucleus J ≤ n) {A : H}
    (a : A ∈ generated J (candidates fit n)) :
    ∃ W : ℕ → H, σSup W = A ∧ ∀ i, W i ∈ candidates fit n := by
  let T := {F : H | ∃ W : ℕ → H, σSup W = F ∧ ∀ i, W i ∈ candidates fit n}
  have sub : candidates fit n ⊆ T := fun F h => ⟨fun _ => F, σSup_const _, fun _ => h⟩
  have fam : ReportFamily J T := by
    refine ⟨fun U => sub (candidate_old old U), ?_, ?_⟩
    · rintro _ _ ⟨V, rfl, good⟩ ⟨W, rfl, ok⟩
      let R (i j) := V i ⊓ W j
      refine ⟨fun k => R k.unpair.1 k.unpair.2, ?_, fun k => candidate_inf (good _) (ok _)⟩
      rw [flatten R, SigmaFrame.σSup_inf_eq]
      exact congrArg σSup (funext fun _ => (SigmaFrame.inf_σSup_eq _ _).symm)
    intro W ok
    choose V eq good using ok
    exact ⟨_, (flatten V).trans (congrArg σSup (funext eq)), fun k => good _ _⟩
  exact generated_le fam sub a

/-- Relative success after reconstruction uses candidate reports directly.
Any generated report can be split back into a countable cover by candidates. -/
theorem rebuild_iff (old : taskNucleus J ≤ n) (P : LowerSet H) (D : H) :
    D ∈ rebuild fit n P ↔
    ∃ W : ℕ → H, D ≤ σSup W ∧ ∀ i, W i ∈ candidates fit n ∧ W i ⊓ D ∈ P := by
  obtain ⟨_, _, t, _, e⟩ := report_range fit (generated_family J (candidates fit n))
  rw [rebuild_eq t e]
  change D ∈ saturate t P ↔ _
  constructor
  · rintro ⟨U, cov, good⟩
    rw [t.map_σSup] at cov
    have inc (i) : t (U i) ∈ generated J (candidates fit n) := e ▸ Set.mem_range_self _
    choose V eq ok using fun i => candidate_cover old (inc i)
    refine ⟨fun k => V k.unpair.1 k.unpair.2, ?_, fun k => ⟨ok _ _, ?_⟩⟩
    · rw [flatten V, funext eq]
      exact cov
    exact P.lower (inf_le_inf_right D
      ((le_σSup _ _).trans (eq k.unpair.1).le)) (good k.unpair.1)
  rintro ⟨W, cov, ok⟩
  have inc (i) : W i ∈ Set.range t := by
    rw [e]
    exact subset_generated _ _ (ok i).1
  choose U eq using inc
  exact ⟨U, by rw [t.map_σSup, funext eq]; exact cov,
    fun i => by rw [eq i]; exact (ok i).2⟩

theorem accepts_iff (old : taskNucleus J ≤ n) :
    AcceptsCovers fit n ↔ rebuild fit n ≤ n := by
  constructor
  · intro h P D d
    obtain ⟨_, cov, ok⟩ := (rebuild_iff old P D).mp d
    exact h.lift cov ok
  intro le W good
  exact le _ ((rebuild_iff old _ _).mpr ⟨W, le_rfl, fun i => ⟨good i, i, inf_le_left⟩⟩)

theorem detects_iff (old : taskNucleus J ≤ n) :
    DetectsFailure fit n ↔ n ≤ rebuild fit n := by
  constructor
  · exact fun h P D d => (rebuild_iff old P D).mpr (h.cover old d)
  intro le
  constructor
  · apply bot_unique
    intro D d
    obtain ⟨_, _, ok⟩ := (rebuild_iff old _ _).mp (le _ d)
    exact (ok 0).2
  intro D E sub pos d
  obtain ⟨W, cov, ok⟩ := (rebuild_iff old _ _).mp (le _ d)
  apply pos
  rw [← inf_eq_right.mpr (sub.trans cov), SigmaFrame.σSup_inf_eq]
  exact bot_unique (σSup_le _ _ fun i => ((ok i).2 _ (ok i).1 le_rfl).le)


/-- A nucleus accepting covers has a greatest fitted observer below
it. Its reports are exactly the fitted core of the binary candidates. -/
theorem AcceptsCovers.logic_le (h : AcceptsCovers fit n) (S : Observer μ fit) :
    logic S ≤ n ↔ S.val ⊆ candidates fit n := by
  constructor
  · intro le
    simpa only [candidates_logic] using candidates_mono le
  intro sub P D d
  obtain ⟨W, cov, ok⟩ := (logic_iff S P D).mp d
  exact h.lift cov (fun i => ⟨sub (ok i).1, (ok i).2⟩)

theorem AcceptsCovers.greatest (h : AcceptsCovers fit n) (old : taskNucleus J ≤ n) :
    IsGreatest {S : Observer μ fit | logic S ≤ n}
      (⟨_, fitCore_refinement fit (h.family old)⟩ : Observer μ fit) := by
  refine ⟨(h.logic_le _).mpr (fitCore_subset _), ?_⟩
  intro S s
  exact S.property.le_fitCore fit ((h.logic_le S).mp s)

/-- On the other side, for a nucleus detecting failures, an observer
dominates it precisely when it contains its binary candidates. -/
theorem DetectsFailure.le_logic (h : DetectsFailure fit n) (old : taskNucleus J ≤ n)
    (S : Observer μ fit) : n ≤ logic S ↔ candidates fit n ⊆ S.val := by
  constructor
  · intro le
    simpa only [candidates_logic] using candidates_mono le
  intro sub P D d
  obtain ⟨W, cov, ok⟩ := h.cover old d
  exact (logic_iff S P D).mpr ⟨W, cov, fun i => ⟨sub (ok i).1, (ok i).2⟩⟩

theorem DetectsFailure.least (h : DetectsFailure fit n) (old : taskNucleus J ≤ n)
    (ref : Refinement μ fit (generated J (candidates fit n))) :
    IsLeast {S : Observer μ fit | n ≤ logic S} ⟨_, ref⟩ := by
  refine ⟨(h.le_logic old _).mpr (subset_generated _ _), ?_⟩
  intro S s
  exact generated_le (S.property.family fit) ((h.le_logic old S).mp s)

/-- Reconstruction of a join always gives the genuine observer join. -/
theorem rebuild_join (C : Set (Observer μ fit)) :
    rebuild fit (taskNucleus J ⊔ sSup (logic '' C)) = logic (sSup C) := by
  let j := taskNucleus J ⊔ sSup (logic '' C)
  have le (S : Observer μ fit) (s : S ∈ C) : logic S ≤ j :=
    (le_sSup (Set.mem_image_of_mem _ s)).trans le_sup_right
  have upper : j ≤ logic (sSup C) := by
    refine sup_le ?_ (sSup_le ?_)
    · rw [← logic_bottom, logic_le_iff]
      exact bot_le
    rintro _ ⟨S, s, rfl⟩
    exact logic_le_iff.mpr (le_sSup s)
  refine le_antisymm ((rebuild_mono upper).trans (rebuild_logic _).le) ?_
  have sub : (sSup C).val ⊆ generated J (candidates fit j) := by
    rw [Observer.join_reports]
    apply generated_le (generated_family _ _)
    rintro _ ⟨_, ⟨S, s, rfl⟩, a⟩
    apply subset_generated
    apply candidates_mono (le S s)
    rwa [candidates_logic]
  obtain ⟨_, _, t, _, e⟩ := report_range fit ((sSup C).property.family fit)
  obtain ⟨_, _, r, _, f⟩ := report_range fit (generated_family J (candidates fit j))
  rw [logic_eq _ t e, rebuild_eq r f]
  apply nucleus_le
  rw [e, f]
  exact sub

theorem join_detects (C : Set (Observer μ fit)) :
    DetectsFailure fit (taskNucleus J ⊔ sSup (logic '' C)) := by
  rw [detects_iff le_sup_left, rebuild_join]
  refine sup_le ?_ (sSup_le ?_)
  · rw [← logic_bottom, logic_le_iff]
    exact bot_le
  rintro _ ⟨S, s, rfl⟩
  exact logic_le_iff.mpr (le_sSup s)

theorem join_accepts_iff (C : Set (Observer μ fit)) :
    AcceptsCovers fit (taskNucleus J ⊔ sSup (logic '' C)) ↔
    logic (sSup C) = taskNucleus J ⊔ sSup (logic '' C) := by
  rw [accepts_iff le_sup_left, rebuild_join]
  have le := (detects_iff le_sup_left).mp (join_detects C)
  rw [rebuild_join] at le
  exact ⟨fun h => le_antisymm h le, fun e => e.le⟩

theorem candidates_meet (C : Set (Observer μ fit)) :
    candidates fit (sInf (logic '' C)) = {F | ∀ S ∈ C, F ∈ S.val} := by
  ext A
  constructor
  · intro h S s
    have le : sInf (logic '' C) ≤ logic S := sInf_le (Set.mem_image_of_mem _ s)
    simpa only [candidates_logic] using (candidates_mono le h)
  intro h U cov
  apply Nucleus.open_le_iff.mp
  apply le_sInf
  rintro _ ⟨S, s, rfl⟩
  apply Nucleus.open_le_iff.mpr
  have a : A ∈ candidates fit (logic S) := by rw [candidates_logic]; exact h S s
  exact a U cov

theorem meet_accepts (C : Set (Observer μ fit)) :
    AcceptsCovers fit (sInf (logic '' C)) := by
  have old : taskNucleus J ≤ sInf (logic '' C) := by
    apply le_sInf
    rintro _ ⟨S, s, rfl⟩
    rw [← logic_bottom, logic_le_iff]
    exact bot_le
  rw [accepts_iff old]
  apply le_sInf
  rintro _ ⟨S, s, rfl⟩
  have le : sInf (logic '' C) ≤ logic S := sInf_le (Set.mem_image_of_mem _ s)
  exact (rebuild_mono le).trans (rebuild_logic _).le

theorem meet_eq_iff (C : Set (Observer μ fit)) :
    logic (sInf C) = sInf (logic '' C) ↔
      DetectsFailure fit (sInf (logic '' C)) ∧
        ∀ A ∈ candidates fit (sInf (logic '' C)),
          SeparatesAt (candidates fit (sInf (logic '' C))) A := by
  have old : taskNucleus J ≤ sInf (logic '' C) := by
    apply le_sInf
    rintro _ ⟨S, s, rfl⟩
    rw [← logic_bottom, logic_le_iff]
    exact bot_le
  have rep := representable_iff old
  rw [and_iff_right (meet_accepts C)] at rep
  rw [← rep]
  refine ⟨fun eq => ⟨_, eq⟩, ?_⟩
  rintro ⟨S, e⟩
  have eq : S = sInf C := by
    refine le_antisymm (le_sInf ?_) (logic_le_iff.mp ?_)
    · intro T t
      rw [← logic_le_iff, e]
      exact sInf_le (Set.mem_image_of_mem _ t)
    rw [e]
    apply le_sInf
    rintro _ ⟨T, t, rfl⟩
    exact logic_le_iff.mpr (sInf_le t)
  exact (congrArg logic eq.symm).trans e


end
end LocaleLean.Integration.EventTask
