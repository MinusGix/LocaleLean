/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.DeadlineRefinements
import LocaleLean.Integration.ObserverRefinement

/-! # The least fitted observer for a deadline problem

When the forced reports solve the task, each of their opens is covered
by relatively clopen pieces of old opens. This supplies the missing
fitness argument for the intersection of the solving observers.
-/

namespace LocaleLean.Integration.TailLaw
open SigmaCompleteLattice SigmaValuation Conditioning
open SigmaSublocale (IsFitted)
noncomputable section
universe u
variable {X : Type u} [SigmaFrame X] {μ : SigmaValuation X} [IsFiniteValuation μ]
  (fit : IsFitted X) {A : ℕ → ℕ → X}

local notation "H" => Hull μ fit
local notation "J" => embed μ fit
local notation "T" => TraceOpen μ fit A
local notation "Tr" => Set.ofPred T

include fit in
theorem decisions_refinement (μ : SigmaValuation X) [IsFiniteValuation μ] (D : ℕ → X) :
    Refinement μ fit (tests μ fit D Set.univ) := by
  let s := decisions μ D
  let p : Presentation (law fit s) (mass μ fit) := {
    map := incl fit s
    mass := fun _ => rfl
    faithful := faithful μ fit
    boolean := hull_boolean fit
    generates := by
      intro P old comp join F
      obtain ⟨U, V, c, rfl⟩ := (hull_covers fit).normal_form
        (faithful μ fit) (complemented μ fit) F
      exact join V fun i => comp _ _ (c i) (old (base fit s (U i))) }
  refine ⟨?_, p.observation, ⟨_, _, _, inferInstance, fitted fit s, p, rfl⟩, fun F => ?_⟩
  · rintro _ ⟨U, rfl⟩
    exact Test.old U
  change p.interior F = F ↔ Test fit s F
  rw [p.interior_eq_iff]
  exact ⟨by rintro ⟨V, rfl⟩; exact V.property, fun hF => ⟨⟨F, hF⟩, rfl⟩⟩

include fit in
theorem Cheap.refinement {ε : ℝ} {S : Set H} (h : Cheap μ fit ε S) :
    Refinement μ fit S := by
  obtain ⟨D, _, rfl, _⟩ := h
  exact decisions_refinement fit μ D

include fit in
theorem TraceOpen.old (V : X) : T (J V) := fun _ _ => ⟨V, rfl⟩

include fit in
theorem TraceOpen.inf {F G : H} (f : T F) (g : T G) : T (F ⊓ G) := by
  intro E ok
  obtain ⟨U, u⟩ := f E ok
  obtain ⟨V, v⟩ := g E ok
  exact ⟨U ⊓ V, by rw [map_inf, sup_inf_right, u, v, ← sup_inf_right]⟩

include fit in
theorem TraceOpen.join (f : ℕ → H) (hf : ∀ i, T (f i)) : T (σSup f) := by
  intro E ok
  choose V h using fun i => hf i E ok
  exact ⟨σSup V, by rw [SigmaFrameHom.map_σSup, σSup_sup_eq, funext h, ← σSup_sup_eq]⟩

include fit in
/-- Solvability supplies the fitness of the forced tests. Closed density
is inherited from the original reports. -/
theorem trace_refinement (solve : Solves μ fit A Tr) : Refinement μ fit Tr := by
  have fam : ReportFamily J Tr :=
    ⟨TraceOpen.old fit, TraceOpen.inf fit, TraceOpen.join fit⟩
  apply Refinement.of_separates fit fam
  intro F B hf _ bad
  obtain ⟨W, cov, ok⟩ := solve
  obtain ⟨i, out⟩ : ∃ i, ¬ F ⊓ W i ≤ B := by
    by_contra! all
    apply bad
    rw [← inf_top_eq F, ← cov, SigmaFrame.inf_σSup_eq]
    exact σSup_le _ _ all
  have good : On A J (F ⊓ W i) := by
    intro k
    obtain ⟨n, hn⟩ := (ok i).2 k
    exact ⟨n, bot_unique ((inf_le_inf_left _ inf_le_right).trans hn.le)⟩
  obtain ⟨E, off, disj⟩ := On.closed_region fit good
  have w := fam.inf hf (ok i).1
  obtain ⟨V, eq⟩ := (show T _ from w) E off
  obtain ⟨C, D, top, ne, le⟩ := separate_trace fit eq (disj.le.trans bot_le) out
  exact ⟨_, _, fam.sup (fam.old E) (fam.old C), fam.inf (fam.old D) w,
    top_unique (top.ge.trans (sup_le_sup_right inf_le_left _)), ne, le⟩

include fit in
theorem Refinement.contains_trace {S : Set H} (ref : Refinement μ fit S)
    (solve : Solves μ fit A S) : Tr ⊆ S := by
  have fam := ref.family fit
  exact fun _ h => TraceOpen.forced fit h solve (fun _ a V => fam.inf (fam.old V) a) fam.join

include fit in
/-- A least representable solution exists exactly when the old closed
regions supporting all deadlines admit a cover by trace-open subregions.
This test does not quantify over alternative observers. -/
theorem least_fitted_iff (anti : ∀ k, Antitone (A k)) :
    (∃ S, IsLeast {S | Refinement μ fit S ∧ Solves μ fit A S} S) ↔ Solves μ fit A Tr := by
  constructor
  · rintro ⟨S, ⟨ref, solve⟩, least⟩
    have le : S ⊆ Tr := by
      intro F h
      apply (traceOpen_iff fit anti (Solves.null fit solve) F (show (0 : ℝ) < 1 by norm_num)).mpr
      intro R cost good
      exact least (a := R) ⟨Cheap.refinement fit cost, good⟩ h
    rwa [Set.Subset.antisymm (Refinement.contains_trace fit ref solve) le]
  exact fun solve => ⟨_, ⟨trace_refinement fit solve, solve⟩,
    fun {_} h => Refinement.contains_trace fit h.1 h.2⟩

end
end LocaleLean.Integration.TailLaw
