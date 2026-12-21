/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.DiscreteReports

/-! # The least observer of an arbitrary hereditary task

A task specifies good events in the hull. If the good events cover,
the unavoidable reports are precisely the tests agreeing with old
reports on every good event. The largest fitted part of this family
is the only possible least observer. No assumptions on a basis,
the number of questions or the number of answers are needed.
-/

namespace LocaleLean.Integration.EventTask
open SigmaCompleteLattice SigmaValuation Conditioning TailLaw ReportFamily
open SigmaSublocale (IsFitted)
noncomputable section
universe u v w

variable {B : Type u} [SigmaFrame B]

/-- A patch supports the task if each question has an answer justified
throughout that patch. No compatibility on overlaps is demanded. -/
def supports {Q : Type v} {Ans : Q → Type w} (U : ∀ q, Ans q → B) : Set B :=
  {D | ∀ q, ∃ a, D ≤ U q a}

theorem hereditary {Q : Type v} {Ans : Q → Type w} (U : ∀ q, Ans q → B) :
    IsLowerSet (supports U) := by
  intro D E le good q
  obtain ⟨a, ha⟩ := good q
  exact ⟨a, le.trans ha⟩

/-- Good events which are also reports give a countable cover. -/
def Solves (P S : Set B) : Prop :=
  ∃ W : ℕ → B, σSup W = ⊤ ∧ ∀ i, W i ∈ S ∧ W i ∈ P

theorem Solves.mono {P S T : Set B} (h : Solves P S) (le : S ⊆ T) : Solves P T := by
  obtain ⟨W, full, ok⟩ := h
  exact ⟨W, full, fun i => ⟨le (ok i).1, (ok i).2⟩⟩

variable {X : Type u} [SigmaFrame X]

/-- Observable locally on every good event, with the old report allowed
to depend on the event. -/
def traces (b : X →σ B) (P : Set B) : Set B :=
  {F | ∀ D ∈ P, ∃ V, F ⊓ D = b V ⊓ D}

theorem trace_family (b : X →σ B) (P : Set B) : ReportFamily b (traces b P) := by
  refine ⟨fun V _ _ => ⟨V, rfl⟩, ?_, ?_⟩
  · intro F G f g D good
    obtain ⟨U, e⟩ := f D good
    obtain ⟨V, d⟩ := g D good
    exact ⟨U ⊓ V, by rw [b.map_inf, inf_inf_distrib_right F G, e, d,
      ← inf_inf_distrib_right]⟩
  intro f h D good
  choose V eq using fun i => h i D good
  exact ⟨σSup V, by rw [b.map_σSup, SigmaFrame.σSup_inf_eq, funext eq,
    ← SigmaFrame.σSup_inf_eq]⟩

/-- Every solving report family contains the trace tests. -/
theorem forced {b : X →σ B} {P S : Set B} (s : ReportFamily b S)
    (solve : Solves P S) : traces b P ⊆ S := by
  obtain ⟨W, cov, ok⟩ := solve
  intro F h
  rw [← inf_top_eq F, ← cov, SigmaFrame.inf_σSup_eq]
  apply s.join
  intro i
  obtain ⟨V, eq⟩ := h _ (ok i).2
  rw [eq]
  exact s.inf (s.old V) (ok i).1

/-- A solution whose only new data is one integer, each value of
which already supports the whole task. -/
def ByLabel (b : X →σ B) (P S : Set B) : Prop :=
  ∃ a : Set ℕ →σ B, S = labelReports b a ∧ ∀ i : ℕ, a {i} ∈ P

theorem ByLabel.solves {b : X →σ B} {P S} (h : ByLabel b P S) : Solves P S := by
  obtain ⟨a, rfl, good⟩ := h
  exact ⟨_, label_cover a, fun i => ⟨label_mem b a i, good i⟩⟩

theorem ByLabel.decisions {b : X →σ B} {P S} (h : ByLabel b P S) : DecisionGenerated b S := by
  obtain ⟨a, rfl, _⟩ := h
  exact label_decisions b a

/-- A discrete observation adds no distinctions on each of its cells. -/
theorem label_trace (b : X →σ B) (a : Set ℕ →σ B) (n : ℕ) :
    labelReports b a ⊆ traces b {a {n}} := by
  apply generated_le (trace_family _ _)
  rintro _ ⟨A, rfl⟩ _ (rfl : _ = a {n})
  by_cases h : n ∈ A
  · exact ⟨⊤, by rw [inf_eq_right.mpr (a.monotone (Set.singleton_subset_iff.mpr h)),
      b.map_top, top_inf_eq]⟩
  have e : A ⊓ ({n} : Set ℕ) = ⊥ := Set.disjoint_singleton_right.mpr h |>.eq_bot
  exact ⟨⊥, by rw [← a.map_inf, e, a.map_bot, b.map_bot, bot_inf_eq]⟩

/-- Disjointize any countable solution, reserving one cell for an
arbitrary good event. No basis, regularity or measure is used. -/
theorem isolate_label (b : X →σ B) (bool : ComplementedLattice B)
    {P : Set B} (down : IsLowerSet P) (possible : Solves P Set.univ) {D : B} (d : D ∈ P) :
    ∃ T, ByLabel b P T ∧ D ∈ T ∧ T ⊆ traces b {D} := by
  obtain ⟨W, cov, good⟩ := possible
  let V : ℕ → B
    | 0 => D
    | i+1 => W i
  choose C comp using fun n => bool.exists_isCompl (V n)
  let U := fun i => (⟨V i, C i, comp i⟩ : Clopen B)
  have full : σSup (fun i => (U i).elt) = ⊤ :=
    top_unique (cov.ge.trans (σSup_le _ _ fun i => le_σSup V (i+1)))
  let a := Search.firstAnswer U full
  have cell : a {0} = D := by
    dsimp only [a]
    rw [Search.firstAnswer_eq]
    change D ⊓ ⊤ = D
    exact inf_top_eq _
  refine ⟨labelReports b a, ⟨a, rfl, ?_⟩, cell ▸ label_mem b a 0,
    cell ▸ label_trace b a 0⟩
  rintro (_ | i)
  · exact cell.symm ▸ d
  dsimp only [a]
  rw [Search.firstAnswer_eq]
  exact down inf_le_left (good i).2

/-- These discrete solutions suffice to test unavoidability. -/
theorem traces_by_labels (b : X →σ B) (bool : ComplementedLattice B)
    {P : Set B} (down : IsLowerSet P) (possible : Solves P Set.univ) (F : B) :
    F ∈ traces b P ↔ ∀ S, ByLabel b P S → F ∈ S := by
  refine ⟨fun S _ h => forced h.decisions.1 h.solves S, fun h D d => ?_⟩
  obtain ⟨T, ok, _, tr⟩ := isolate_label b bool down possible d
  exact tr (h T ok) D rfl

/-- The same computation works for any class of observers containing
the single-label solutions and admitting a greatest part of the trace
family. The forward direction uses heredity. -/
theorem least_in_class (b : X →σ B) (bool : ComplementedLattice B)
    {P : Set B} (down : IsLowerSet P) (allowed : Set (Set B))
    (valid : ∀ S ∈ allowed, ReportFamily b S)
    (labels : ∀ S, ByLabel b P S → S ∈ allowed)
    {T : Set B} (core : IsGreatest {S | S ∈ allowed ∧ S ⊆ traces b P} T) :
    (∃ S, IsLeast {S | S ∈ allowed ∧ Solves P S} S) ↔ Solves P T := by
  constructor
  · rintro ⟨S, ⟨h, ok⟩, least⟩
    apply ok.mono
    refine core.2 ⟨h, fun F f => ?_⟩
    exact (traces_by_labels b bool down (ok.mono (Set.subset_univ _)) F).mpr
      fun A a => least (a := A) ⟨labels A a, a.solves⟩ f
  exact fun ok => ⟨_, ⟨core.1.1, ok⟩, fun {_} h => core.1.2.trans (forced (valid _ h.1) h.2)⟩

variable {μ : SigmaValuation X} [IsFiniteValuation μ] (fit : IsFitted X)
  {P S : Set (Hull μ fit)}
local notation "H" => Hull μ fit
local notation "J" => embed μ fit

include fit in
theorem full : Refinement μ fit Set.univ := by
  have gen : generated J Set.univ = Set.univ := Set.eq_univ_iff_forall.mpr
    fun _ => subset_generated _ _ trivial
  rw [← gen]
  apply generated_of_decisions fit
  intro A _
  obtain ⟨C, c⟩ := (hull_boolean fit).exists_isCompl A
  exact ⟨C, subset_generated _ _ trivial, c⟩

include fit in
theorem solvable_iff :
    (∃ S, Refinement μ fit S ∧ Solves P S) ↔ Solves P Set.univ :=
  ⟨fun ⟨_, _, h⟩ => h.mono (Set.subset_univ _), fun h => ⟨_, full fit, h⟩⟩

include fit in
/-- Make D one cell of a cover. Reveal all remaining pieces only
outside D. Every generated test therefore has old trace on D. -/
theorem isolate (down : IsLowerSet P) (possible : Solves P Set.univ) {D : H} (d : D ∈ P) :
    ∃ T, Refinement μ fit T ∧ Solves P T ∧ D ∈ T ∧ T ⊆ traces J {D} := by
  obtain ⟨T, h, mem, tr⟩ := isolate_label J (hull_boolean fit) down possible d
  exact ⟨T, h.decisions.refinement fit, h.solves, mem, tr⟩

include fit in
/-- Exact computation of all reports shared by the fitted solutions. -/
theorem traces_iff (down : IsLowerSet P) (possible : Solves P Set.univ) (F : H) :
    F ∈ traces J P ↔ ∀ S, Refinement μ fit S → Solves P S → F ∈ S := by
  refine ⟨fun h _ ref solve => forced (ref.family fit) solve h, fun h D d => ?_⟩
  obtain ⟨T, r, ok, _, tr⟩ := isolate fit down possible d
  exact tr (h T r ok) D rfl

include fit in
/-- A candidate computed using only the old reports and good events.
It is always a representable observer. -/
theorem candidate : Refinement μ fit (fitCore (traces J P)) :=
  fitCore_refinement fit (trace_family J P)

include fit in
theorem greatest_lower_bound (down : IsLowerSet P) (possible : Solves P Set.univ) :
    IsGreatest {T | Refinement μ fit T ∧ ∀ S, Refinement μ fit S → Solves P S → T ⊆ S}
      (fitCore (traces J P)) := by
  refine ⟨⟨candidate fit, fun _ r sol => (fitCore_subset _).trans
    (forced (r.family fit) sol)⟩, ?_⟩
  intro T h
  exact h.1.le_fitCore fit fun F f =>
    (traces_iff fit down possible F).mpr fun S r sol => h.2 S r sol f

include fit in
/-- A weakest fitted solution exists exactly when the greatest
fitted part of the trace family covers by good reports. -/
theorem least_iff (down : IsLowerSet P) :
    (∃ S, IsLeast {S | Refinement μ fit S ∧ Solves P S} S) ↔
      Solves P (fitCore (traces J P)) := by
  exact least_in_class J (hull_boolean fit) down {S | Refinement μ fit S}
    (fun _ h => Refinement.family fit h) (fun _ h => h.decisions.refinement fit)
    (fitCore_greatest fit (trace_family J P))

end
end LocaleLean.Integration.EventTask
