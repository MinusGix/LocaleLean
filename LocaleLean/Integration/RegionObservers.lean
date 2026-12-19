/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/

import LocaleLean.Integration.RebuildLogic

/-! # Refining an observer by revealing every subevent of a region

These observers form a copy of an upper interval of the Boolean event
algebra. There is a least such refinement for every feasible hereditary
task. The same calculation works relative to arbitrary regions.
-/

namespace LocaleLean.Integration.EventTask
open SigmaCompleteLattice SigmaValuation Conditioning TailLaw ReportFamily
open SigmaSublocale (IsFitted)
noncomputable section
universe u
variable {X : Type u} [SigmaFrame X] {μ : SigmaValuation X} [IsFiniteValuation μ]
  {fit : IsFitted X}
local notation "H" => Hull μ fit
local notation "J" => embed μ fit

/-- The interior for the original reports on the fixed event algebra. -/
def oldInterior (μ : SigmaValuation X) [IsFiniteValuation μ] (fit : IsFitted X) :
    ObservationInterior (Hull μ fit) :=
  (family_interior fit ((original fit μ).family fit)).choose

local notation "I" => oldInterior μ fit

theorem old_fixed {F : H} : (I).box F = F ↔ F ∈ Set.range J :=
  (family_interior fit ((original fit μ).family fit)).choose_spec F

theorem old_report (F : H) : (I).box F ∈ Set.range J := old_fixed.mp ((I).idem F)

theorem old_le {F G : H} (f : F ∈ Set.range J) (le : F ≤ G) : F ≤ (I).box G :=
  (I).greatest (old_fixed.mpr f) le

theorem old_mem {S : Set H} (s : ReportFamily J S) (F : H) : (I).box F ∈ S := by
  obtain ⟨U, e⟩ := old_report F
  exact e ▸ s.old U

/-- Revealing a region and every one of its subevents always gives
a fitted observer. Every generator is a countable union of closed
generators, whose complements were already available. -/
def reveal (R : H) : Observer μ fit :=
  ⟨generated J (Set.Iic R), by
    apply generated_refinement fit
    intro F f
    obtain ⟨U, V, c, eq⟩ := (hull_covers fit).normal_form
      (faithful μ fit) (complemented μ fit) F
    rw [← eq]
    apply SeparatesAt.join
    intro i
    exact SeparatesAt.of_complement
      (subset_generated J _ (show V i ≤ R from (le_σSup V i).trans (eq.le.trans f)))
      ((generated_family J _).old _) (c i).symm⟩

theorem mem_reveal {R F : H} (le : F ≤ R) : F ∈ (reveal R).val :=
  subset_generated J (Set.Iic R) le

theorem reveal_le_iff {S : Observer μ fit} {R : H} :
    reveal R ≤ S ↔ ∀ F ≤ R, F ∈ S.val :=
  ⟨fun le _ sub => le (mem_reveal sub), fun h =>
    generated_le (S.property.family fit) (fun F sub => h F sub)⟩

/-- A report after revealing R can be made by an old report
together with extra evidence supported on R. -/
theorem reveal_iff {R F : H} : F ∈ (reveal R).val ↔ F ≤ (I).box F ⊔ R := by
  constructor
  · have h : ReportFamily J {A | A ≤ (I).box A ⊔ R} := by
      refine ⟨fun U => (old_le (Set.mem_range_self U) le_rfl).trans le_sup_left, ?_, ?_⟩
      · intro A B a b
        change A ⊓ B ≤ (I).box (A ⊓ B) ⊔ R
        rw [(I).inf, sup_inf_right]
        exact inf_le_inf a b
      intro W ok
      exact σSup_le _ _ fun i =>
        (show W i ≤ (I).box (W i) ⊔ R from ok i).trans
          (sup_le_sup_right ((I).mono (le_σSup W i)) _)
    exact fun a => generated_le h (show Set.Iic R ⊆ _ from
      fun A le => (show A ≤ R from le).trans le_sup_right) a
  intro le
  have e : (I).box F ⊔ (F ⊓ R) = F := by
    rw [sup_inf_left, sup_eq_right.mpr ((I).le F), inf_eq_left.mpr le]
  rw [← e]
  have fam := (reveal R).property.family fit
  exact fam.sup (old_mem fam F) (mem_reveal inf_le_right)

/-- Largest event all of whose subevents are already observable. -/
theorem exists_discretePart (S : Observer μ fit) :
    ∃ R : H, (∀ F ≤ R, F ∈ S.val) ∧ ∀ A, (∀ F ≤ A, F ∈ S.val) → A ≤ R := by
  apply greatest_of_σSup (faithful μ fit)
  · refine ⟨⊥, fun F le => ?_⟩
    rw [bot_unique le, ← (J).map_bot]
    exact (S.property.family fit).old _
  intro W ok F le
  rw [← inf_eq_left.mpr le, SigmaFrame.inf_σSup_eq]
  exact (S.property.family fit).join _ fun i => ok i _ inf_le_right

def discretePart (S : Observer μ fit) : H := (exists_discretePart S).choose

theorem discretePart_mem (S : Observer μ fit) :
    ∀ F ≤ discretePart S, F ∈ S.val := (exists_discretePart S).choose_spec.1

theorem reveal_discrete_gc :
    GaloisConnection (reveal (μ := μ) (fit := fit)) discretePart := by
  intro R S
  rw [reveal_le_iff]
  exact ⟨(exists_discretePart S).choose_spec.2 R,
    fun le F sub => discretePart_mem S F (sub.trans le)⟩

theorem discrete_reveal (R : H) :
    discretePart (reveal R) = discretePart (⊥ : Observer μ fit) ⊔ R := by
  refine le_antisymm ?_ (sup_le (reveal_discrete_gc.monotone_u bot_le)
    ((reveal_discrete_gc R _).mp le_rfl))
  obtain ⟨K, c⟩ := (hull_boolean fit).exists_isCompl R
  rw [c.symm.le_sup_right_iff_inf_left_le, ← reveal_discrete_gc, reveal_le_iff]
  intro F le
  have mem := discretePart_mem (reveal R) F (le.trans inf_le_left)
  have sub := c.symm.inf_left_le_of_le_sup_right (reveal_iff.mp mem)
  rw [inf_eq_left.mpr (le.trans inf_le_right)] at sub
  rw [Observer.bottom_reports, ← old_fixed]
  exact le_antisymm ((I).le F) sub

theorem reveal_compare {A B : H} :
    reveal A ≤ reveal B ↔ A ≤ discretePart (⊥ : Observer μ fit) ⊔ B := by
  rw [reveal_discrete_gc, discrete_reveal]

/-- The Boolean interval indexing the distinct refinements of this form. -/
def regionEmbedding (μ : SigmaValuation X) [IsFiniteValuation μ] (fit : IsFitted X) :
    Set.Ici (discretePart (⊥ : Observer μ fit)) ↪o Observer μ fit :=
  OrderEmbedding.ofMapLEIff (fun R => reveal R.val) (by
    intro A B
    rw [reveal_compare, sup_eq_right.mpr (show discretePart _ ≤ B.val from B.property)]
    rfl)

theorem exists_needed (S : Observer μ fit) :
    ∃ A : H, ∀ R, A ≤ R ↔ S ≤ reveal R := by
  obtain ⟨Y, ok, max⟩ := greatest_of_σSup (faithful μ fit)
    (fun Y => ∀ F ∈ S.val, F ⊓ Y ≤ (I).box F)
    ⟨⊥, fun _ _ => by rw [inf_bot_eq]; exact bot_le⟩
    (fun W h F f => by
      rw [SigmaFrame.inf_σSup_eq]
      exact σSup_le _ _ fun i => h i F f)
  obtain ⟨A, c⟩ := (hull_boolean fit).exists_isCompl Y
  refine ⟨A, fun R => ⟨?_, ?_⟩⟩
  · intro le F f
    exact reveal_iff.mpr (((c.le_sup_right_iff_inf_left_le).mpr
      (ok F f)).trans (sup_le_sup_left le _))
  intro le
  obtain ⟨K, d⟩ := (hull_boolean fit).exists_isCompl R
  have sub := max K fun F f => d.symm.inf_left_le_of_le_sup_right (reveal_iff.mp (le f))
  exact d.symm.Antitone c sub

/-- Least region whose full revelation dominates an observer. -/
def needed (S : Observer μ fit) := (exists_needed S).choose

theorem needed_reveal_gc :
    GaloisConnection (needed (μ := μ) (fit := fit)) reveal :=
  fun S => (exists_needed S).choose_spec

/-- Countably many good old reports exhaust every good old report
relative to D. Padding with zero handles the empty task. -/
theorem exists_coverage (P : LowerSet H) (D : H) :
    ∃ V : ℕ → H, (∀ i, V i ∈ Set.range J ∧ (V i ⊓ D ∈ P ∨ V i = ⊥)) ∧
      ∀ F ∈ Set.range J, F ⊓ D ∈ P → F ≤ σSup V := by
  obtain ⟨V, good, max⟩ := countable_join (faithful μ fit)
    {F | F ∈ Set.range J ∧ F ⊓ D ∈ P}
  refine ⟨V, fun i => ?_, fun _ f g => max _ ⟨f, g⟩⟩
  rcases good i with h | h
  · exact ⟨h.1, .inl h.2⟩
  exact ⟨⟨⊥, (J).map_bot.trans h.symm⟩, .inr h⟩

def coverage (P : LowerSet H) (D : H) : H := σSup (exists_coverage P D).choose

theorem le_coverage {P : LowerSet H} {D F : H} (f : F ∈ Set.range J) (g : F ⊓ D ∈ P) :
    F ≤ coverage P D := (exists_coverage P D).choose_spec.2 F f g

/-- The part of the hypothetical domain missed by all old certificates. -/
def uncovered (P : LowerSet H) (D : H) : H :=
  D ⊓ ((hull_boolean fit).exists_isCompl (coverage P D)).choose

theorem uncovered_le {P : LowerSet H} {D R : H} :
    uncovered P D ≤ R ↔ D ≤ R ⊔ coverage P D :=
  ((hull_boolean fit).exists_isCompl (coverage P D)).choose_spec.symm.le_sup_right_iff_inf_left_le
    |>.symm

theorem top_reports : (⊤ : Observer μ fit).val = Set.univ := by
  let S : Observer μ fit := ⟨_, full (μ := μ) fit⟩
  have h : S ≤ ⊤ := le_top
  exact Set.Subset.antisymm (Set.subset_univ _) h

/-- Exact regional cost for arbitrary relative tasks. -/
theorem reveal_logic (P : LowerSet H) (D R : H) :
    D ∈ logic (reveal R) P ↔ D ∈ logic (⊤ : Observer μ fit) P ∧ uncovered P D ≤ R := by
  refine ⟨fun d => ⟨logic_le_iff.mpr le_top _ d, ?_⟩, ?_⟩
  · obtain ⟨W, cov, good⟩ := (logic_iff _ _ _).mp d
    rw [uncovered_le, sup_comm]
    exact cov.trans (σSup_le _ _ fun i => (reveal_iff.mp (good i).1).trans
      (sup_le_sup_right (le_coverage (old_report _) (P.lower
        (inf_le_inf_right _ ((I).le _)) (good i).2)) _))
  rintro ⟨d, small⟩
  obtain ⟨W, cov, good⟩ := (logic_iff _ _ _).mp d
  let V := (exists_coverage P D).choose
  have h := (exists_coverage P D).choose_spec.1
  let A : ℕ → ℕ → H
    | 0, i => W i ⊓ R
    | _+1, i => V i
  apply (logic_iff _ _ _).mpr
  refine ⟨fun k => A k.unpair.1 k.unpair.2, ?_, fun k => ?_⟩
  · rw [flatten]
    have bound : D ≤ (σSup W ⊓ R) ⊔ coverage P D := by
      rw [sup_inf_right]
      exact le_inf (cov.trans le_sup_left) (uncovered_le.mp small)
    rw [SigmaFrame.σSup_inf_eq] at bound
    exact bound.trans (sup_le (le_σSup (fun i => σSup (A i)) 0)
      (le_σSup (fun i => σSup (A i)) 1))
  dsimp only
  generalize k.unpair.1 = j
  cases j with
  | zero =>
    exact ⟨mem_reveal inf_le_right,
      P.lower (inf_le_inf_right D (inf_le_left (a := W k.unpair.2))) (good _).2⟩
  | succ j =>
    refine ⟨(reveal R).property.1 (h k.unpair.2).1, ?_⟩
    rcases (h k.unpair.2).2 with g | z
    · exact g
    change V k.unpair.2 ⊓ D ∈ P
    rw [show V k.unpair.2 = ⊥ from z, bot_inf_eq]
    exact P.lower bot_le (good 0).2

theorem reveal_solves (P : LowerSet H) (R : H) :
    Solves P (reveal R).val ↔ Solves (P : Set H) Set.univ ∧ uncovered P ⊤ ≤ R := by
  have eq (S : Observer μ fit) : Solves P S.val ↔ (⊤ : H) ∈ logic S P := by
    rw [← logic_top]
    exact ⟨fun h => by rw [h]; trivial, fun h =>
      top_unique fun _ _ => (logic S P).lower le_top h⟩
  rw [eq, reveal_logic, ← eq, top_reports]

theorem least_region {P : LowerSet H} (ok : Solves (P : Set H) Set.univ) :
    IsLeast {R : H | Solves P (reveal R).val} (uncovered P ⊤) :=
  ⟨(reveal_solves _ _).mpr ⟨ok, le_rfl⟩, fun _ h => ((reveal_solves _ _).mp h).2⟩


end
end LocaleLean.Integration.EventTask
