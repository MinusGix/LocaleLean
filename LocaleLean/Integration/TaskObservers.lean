/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.TracePatches
import LocaleLean.Integration.SimpleExtension

/-! # Which observers can be the least solution of a task?

An observer must admit a cover by its own reports on each of which
every report agrees with an old one. This condition suffices. One
question with countably many answers then defines it. For a single
new positive test the exact condition is local closedness of the
negative event, and two answers suffice.
-/

namespace LocaleLean.Integration
open SigmaValuation SigmaCompleteLattice Conditioning TailLaw ReportFamily
open SigmaSublocale (IsFitted)
noncomputable section
universe u
variable {X B : Type u} [SigmaFrame X] [SigmaFrame B]

namespace EventTask
variable (b : X →σ B) {P S : Set B}

/-- On a chart the old observer already has all the relative reports. -/
def charts (S : Set B) : Set B :=
  {D | ∀ F ∈ S, ∃ V, F ⊓ D = b V ⊓ D}

theorem polarity : P ⊆ charts b S ↔ S ⊆ traces b P :=
  ⟨fun h _ f _ d => h d _ f, fun h _ d _ f => h f _ d⟩

theorem charts_lower : IsLowerSet (charts b S) := by
  intro D E le c F f
  obtain ⟨V, e⟩ := c F f
  exact ⟨V, by rw [← inf_eq_right.mpr le, ← inf_assoc, e, inf_assoc]⟩

theorem charts_generate (s : ReportFamily b S) (W : ℕ → B) (full : σSup W = ⊤)
    (ok : ∀ n, W n ∈ S ∧ W n ∈ charts b S) :
    S = generated b (Set.range W) := by
  have sub := (polarity b (P := charts b S)).mp (Set.Subset.rfl)
  refine le_antisymm (sub.trans (forced (generated_family _ _)
    ⟨W, full, fun n => ⟨subset_generated _ _ ⟨n, rfl⟩, (ok n).2⟩⟩))
    (generated_le s ?_)
  rintro _ ⟨n, rfl⟩
  exact (ok n).1

/-- One question, asking for a sufficient member of the menu. -/
def menu (W : ℕ → B) := {D | ∃ i, D ≤ W i}

theorem menu_lower (W : ℕ → B) : IsLowerSet (menu W) :=
  fun _ _ le ⟨i, h⟩ => ⟨i, le.trans h⟩

/-- In particular, a countable menu of answers suffices even if
an original task had arbitrarily large question and answer types. -/
theorem charts_menu (s : ReportFamily b S) (ok : Solves (charts b S) S) :
    ∃ W, Solves (menu W) S ∧ S = traces b (menu W) := by
  obtain ⟨W, cov, good⟩ := ok
  have solve : Solves (menu W) S :=
    ⟨W, cov, fun i => ⟨(good i).1, i, le_rfl⟩⟩
  refine ⟨W, solve, le_antisymm ((polarity b).mp ?_) (forced s solve)⟩
  rintro _ ⟨i, le⟩
  exact charts_lower b le (good i).2

/-- A binary menu with no compatibility requirement on the overlap. -/
def either (A D : B) := {F | F ≤ A ∨ F ≤ D}

theorem either_lower (A D : B) : IsLowerSet (either A D) :=
  fun _ _ le h => h.imp (le.trans ·) (le.trans ·)

theorem either_finite (A D : B) : FiniteMenu (either A D) := by
  refine ⟨{A, D}, (Set.finite_singleton D).insert A, ?_, ?_⟩
  · rintro _ (rfl | (rfl : _ = D))
    · exact .inl le_rfl
    exact .inr le_rfl
  rintro F (a | d)
  · exact ⟨A, Set.mem_insert _ _, a⟩
  exact ⟨D, Set.mem_insert_of_mem _ rfl, d⟩

theorem either_solves {A D : B} (cov : A ⊔ D = ⊤) (a : A ∈ S) (d : D ∈ S) :
    Solves (either A D) S := by
  rw [sup_eq_σSup] at cov
  refine ⟨_, cov, ?_⟩
  rintro (_ | i)
  · exact ⟨a, .inl le_rfl⟩
  exact ⟨d, .inr le_rfl⟩

variable {μ : SigmaValuation X} [IsFiniteValuation μ] (fit : IsFitted X)
local notation "H" => Hull μ fit
local notation "J" => embed μ fit

def Induced (S : Set H) : Prop :=
  ∃ P, IsLowerSet P ∧ IsLeast {T | Refinement μ fit T ∧ Solves P T} S

theorem induced_iff {S : Set H} :
    Induced fit S ↔ Refinement μ fit S ∧ Solves (charts J S) S := by
  constructor
  · rintro ⟨P, down, least⟩
    obtain ⟨eq, r, W, cov, good⟩ := (least_trace_iff fit down).mp least
    have sub := (polarity J).mpr eq.le
    exact ⟨r, W, cov, fun i => ⟨(good i).1, sub (good i).2⟩⟩
  rintro ⟨r, solve⟩
  exact ⟨_, charts_lower J, ⟨r, solve⟩, fun {_} h =>
    ((polarity J).mp Set.Subset.rfl).trans (forced (h.1.family fit) h.2)⟩

theorem induced_menu {S : Set H} (h : Induced fit S) :
    ∃ W, IsLeast {T | Refinement μ fit T ∧ Solves (menu W) T} S := by
  obtain ⟨r, c⟩ := (induced_iff fit).mp h
  obtain ⟨W, ok, eq⟩ := charts_menu J (r.family fit) c
  exact ⟨W, (least_trace_iff fit (menu_lower W)).mpr ⟨eq, r, ok⟩⟩

end EventTask

namespace SimpleExtension
open EventTask
variable (b : X →σ B) {A D : B}

/-- A region with old-open complement relative to an old open can
be requested by one two-answer task. -/
theorem either_trace {U V : X} (cov : A ⊔ b U = ⊤) (overlap : A ⊓ b U = b V) :
    traces b (either A (b U)) = reports b A := by
  have s := family b A
  refine le_antisymm (forced s (either_solves cov (self b A) (s.old _)))
    (least _ _ (trace_family _ _) ?_)
  rintro F (a | u)
  · exact ⟨⊤, by rw [b.map_top, top_inf_eq, inf_eq_right.mpr a]⟩
  exact ⟨V, by rw [← overlap, inf_assoc, inf_eq_right.mpr u]⟩

theorem complement_locallyClosed_of_charts (c : IsCompl A D)
    (solve : Solves (charts b (reports b A)) (reports b A)) : LocallyClosed b D := by
  obtain ⟨W, cov, ok⟩ := solve
  choose U sub bound using fun i => outside b A (ok i).1
  choose V eq using fun i => (ok i).2 A (self b A)
  have cover : D ≤ b (σSup U) := by
    rw [b.map_σSup]
    rw [← top_inf_eq D]
    apply c.symm.inf_left_le_of_le_sup_right
    rw [← cov]
    exact σSup_le _ _ fun i => (bound i).trans (sup_le_sup_right (le_σSup (fun n => b (U n)) i) _)
  have inter : b (σSup fun i => V i ⊓ U i) = A ⊓ b (σSup U) := by
    rw [b.map_σSup, b.map_σSup, SigmaFrame.inf_σSup_eq]
    apply congrArg σSup
    funext i
    rw [b.map_inf, ← inf_eq_right.mpr (sub i), ← inf_assoc, ← eq i, inf_assoc,
      inf_eq_right.mpr (sub i)]
  refine ⟨σSup U, σSup fun i => V i ⊓ U i, ?_, ?_⟩
  · rw [inter, sup_inf_left, c.symm.sup_eq_top, top_inf_eq, sup_eq_right.mpr cover]
  rw [inter, ← inf_assoc, c.symm.inf_eq_bot, bot_inf_eq]

variable {μ : SigmaValuation X} [IsFiniteValuation μ] (fit : IsFitted X)
local notation "H" => Hull μ fit
local notation "J" => embed μ fit

theorem either_least {A : H} {U V : X} (cov : A ⊔ J U = ⊤) (overlap : A ⊓ J U = J V) :
    IsLeast {S | Refinement μ fit S ∧ Solves (either A (J U)) S} (reports J A) := by
  have e := either_trace J cov overlap
  have s := either_solves cov (self J A) ((family J A).old U)
  have ref := finite_descent fit (either_finite _ _) (either_lower _ _) (e.symm ▸ s)
  exact (least_trace_iff fit (either_lower _ _)).mpr ⟨e.symm, e ▸ ref, s⟩

theorem induced_iff {A D : H} (c : IsCompl A D) :
    Induced fit (reports J A) ↔ LocallyClosed J D := by
  refine ⟨fun h => complement_locallyClosed_of_charts J c
    ((EventTask.induced_iff fit).mp h).2, ?_⟩
  rintro ⟨U, V, e, d⟩
  have full : A ⊔ J U = ⊤ := by rw [e, ← sup_assoc, c.sup_eq_top, top_sup_eq]
  have cap : A ⊓ J U = J V := by
    rw [e, inf_sup_left, c.inf_eq_bot, bot_sup_eq,
      inf_eq_right.mpr (c.le_left_iff.mpr (disjoint_iff.mpr d).symm)]
  exact ⟨_, either_lower _ _, either_least fit full cap⟩

end SimpleExtension
end
end LocaleLean.Integration
