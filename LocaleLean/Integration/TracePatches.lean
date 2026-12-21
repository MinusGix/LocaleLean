/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.FiniteDescent

/-! # Two passes for the largest forced part of a good event

The first pass keeps regions on which membership can be justified
separately relative to each possible good event. For a good target a
second pass already gives the greatest report with all old traces.
Thus leastness can be tested just by covering and separating these
patches, without constructing the greatest fitted subfamily.
-/

namespace LocaleLean.Integration.EventTask
open SigmaCompleteLattice SigmaValuation Conditioning ReportFamily TailLaw
open SigmaSublocale (IsFitted)
noncomputable section
universe u
variable {X B : Type u} [SigmaFrame X] [SigmaFrame B] {ν : SigmaValuation B}
  (b : X →σ B) (P : Set B)

/-- On each good event D, W can be sandwiched between its own trace
and that of A using an old report. -/
def Admissible (A W : B) : Prop :=
  W ≤ A ∧ ∀ D ∈ P, ∃ V, W ⊓ D ≤ b V ∧ b V ⊓ D ≤ A

variable (faith : Random.IsFaithful ν)

include faith in
theorem greatest_admissible (A : B) : ∃ W, Admissible b P A W ∧
    ∀ F, Admissible b P A F → F ≤ W := by
  apply greatest_of_σSup faith
  · refine ⟨⊥, bot_le, fun _ _ => ⟨⊥, by rw [bot_inf_eq]; exact bot_le, ?_⟩⟩
    rw [b.map_bot, bot_inf_eq]
    exact bot_le
  intro f h
  refine ⟨σSup_le _ _ fun i => (h i).1, fun D good => ?_⟩
  choose V lo hi using fun i => (h i).2 D good
  refine ⟨σSup V, ?_, ?_⟩
  · rw [SigmaFrame.σSup_inf_eq, b.map_σSup]
    exact σSup_le_σSup lo
  rw [b.map_σSup, SigmaFrame.σSup_inf_eq]
  exact σSup_le _ _ hi

def pass (A : B) : B := (greatest_admissible b P faith A).choose

theorem pass_spec (A : B) : Admissible b P A (pass b P faith A) :=
  (greatest_admissible b P faith A).choose_spec.1

theorem pass_le (A : B) : pass b P faith A ≤ A := (pass_spec b P faith A).1

theorem le_pass {A W : B} (h : Admissible b P A W) : W ≤ pass b P faith A :=
  (greatest_admissible b P faith A).choose_spec.2 W h

theorem pass_mono : Monotone (pass b P faith) := by
  intro A D le
  have h := pass_spec b P faith A
  refine le_pass _ _ _ ⟨h.1.trans le, fun E e => ?_⟩
  obtain ⟨V, lo, hi⟩ := h.2 E e
  exact ⟨V, lo, hi.trans le⟩

theorem pass_eq_iff (F : B) : pass b P faith F = F ↔ F ∈ traces b P := by
  constructor
  · intro e D d
    obtain ⟨V, lo, hi⟩ := (pass_spec b P faith F).2 D d
    rw [e] at lo
    exact ⟨V, le_antisymm (le_inf lo inf_le_right) (le_inf hi inf_le_right)⟩
  intro trace
  refine le_antisymm (pass_le _ _ _ _) (le_pass _ _ _ ⟨le_rfl, fun D d => ?_⟩)
  obtain ⟨V, eq⟩ := trace D d
  exact ⟨V, eq.le.trans inf_le_left, eq.ge.trans inf_le_left⟩

/-- The candidate patch contained in A. -/
def patch (A : B) := pass b P faith (pass b P faith A)

theorem patch_le (A : B) : patch b P faith A ≤ A :=
  (pass_le _ _ _ _).trans (pass_le _ _ _ _)

theorem trace_le_patch {A F : B} (trace : F ∈ traces b P) (le : F ≤ A) :
    F ≤ patch b P faith A := by
  have e := (pass_eq_iff b P faith F).mpr trace
  exact e.ge.trans (pass_mono b P faith (e.ge.trans (pass_mono b P faith le)))

/-- Two passes suffice for a good target. The second pass on A picks
one old V. The first pass on every other D then supplies the trace
of V restricted to A, by intersecting the two old tests. -/
theorem patch_mem {A : B} (good : A ∈ P) : patch b P faith A ∈ traces b P := by
  obtain ⟨V, lo, hi⟩ := (pass_spec b P faith (pass b P faith A)).2 A good
  change patch b P faith A ⊓ A ≤ _ at lo
  rw [inf_eq_left.mpr (patch_le b P faith A)] at lo
  have tr : b V ⊓ A ∈ traces b P := by
    intro D d
    obtain ⟨U, left, right⟩ := (pass_spec b P faith A).2 D d
    refine ⟨V ⊓ U, ?_⟩
    rw [b.map_inf]
    apply le_antisymm
    · exact le_inf (le_inf (inf_le_left.trans inf_le_left)
        ((inf_le_inf_right _ hi).trans left)) inf_le_right
    exact le_inf (le_inf (inf_le_left.trans inf_le_left)
      ((inf_le_inf_right _ inf_le_right).trans right)) inf_le_right
  have eq := le_antisymm (le_inf lo (patch_le b P faith A))
    (trace_le_patch b P faith tr inf_le_right)
  rwa [eq]

theorem patch_greatest {A : B} (good : A ∈ P) :
    IsGreatest {F | F ∈ traces b P ∧ F ≤ A} (patch b P faith A) :=
  ⟨⟨patch_mem b P faith good, patch_le _ _ _ _⟩, fun _ h => trace_le_patch _ _ _ h.1 h.2⟩

theorem patch_cover_iff (down : IsLowerSet P) :
    Solves P (traces b P) ↔ ∃ D : ℕ → B, (∀ i, D i ∈ P) ∧
      σSup (fun i => patch b P faith (D i)) = ⊤ := by
  constructor
  · rintro ⟨D, cov, ok⟩
    exact ⟨D, fun i => (ok i).2, top_unique (cov.ge.trans
      (σSup_le_σSup fun i => trace_le_patch _ _ _ (ok i).1 le_rfl))⟩
  rintro ⟨D, ok, cov⟩
  exact ⟨_, cov, fun i => ⟨patch_mem b P faith (ok i), down (patch_le _ _ _ _) (ok i)⟩⟩

/-- Every good event in a chosen menu can be replaced by its patch.
For a covering menu the task forces the whole generated family. -/
theorem patches_generate (down : IsLowerSet P) (D : ℕ → B) (good : ∀ i, D i ∈ P)
    (cov : σSup (fun i => patch b P faith (D i)) = ⊤) :
    traces b P = generated b (Set.range fun i => patch b P faith (D i)) := by
  refine le_antisymm (forced (generated_family _ _) ⟨_, cov, fun i =>
    ⟨subset_generated _ _ (Set.mem_range_self i), down (patch_le _ _ _ _) (good i)⟩⟩)
    (generated_le (trace_family _ _) ?_)
  rintro _ ⟨i, rfl⟩
  exact patch_mem b P faith (good i)

section Measured
variable {μ : SigmaValuation X} [IsFiniteValuation μ] (fit : IsFitted X)
local notation "H" => Hull μ fit
local notation "J" => embed μ fit

theorem least_trace_iff {P S : Set H} (down : IsLowerSet P) :
    IsLeast {T | Refinement μ fit T ∧ Solves P T} S ↔
      S = traces J P ∧ Refinement μ fit S ∧ Solves P S := by
  constructor
  · rintro ⟨⟨r, ok⟩, least⟩
    refine ⟨le_antisymm ?_ (forced (r.family fit) ok), r, ok⟩
    intro F f
    exact (traces_iff fit down (ok.mono (Set.subset_univ _)) F).mpr
      fun T t sol => least (a := T) ⟨t, sol⟩ f
  rintro ⟨rfl, r, ok⟩
  exact ⟨⟨r, ok⟩, fun {_} h => forced (h.1.family fit) h.2⟩

/-- Only countably many good events and their separation witnesses
are needed. In particular every least solution has a countable family
of generators relative to the old reports. -/
theorem least_patches_iff {P : Set H} (down : IsLowerSet P) :
    (∃ S, IsLeast {S | Refinement μ fit S ∧ Solves P S} S) ↔
    ∃ D : ℕ → H, (∀ i, D i ∈ P) ∧
      σSup (fun i => patch J P (faithful μ fit) (D i)) = ⊤ ∧
      ∀ i, SeparatesAt (traces J P) (patch J P (faithful μ fit) (D i)) := by
  constructor
  · rintro ⟨S, least⟩
    obtain ⟨rfl, ref, solve⟩ := (least_trace_iff fit down).mp least
    obtain ⟨D, good, cov⟩ := (patch_cover_iff J P (faithful μ fit) down).mp solve
    exact ⟨D, good, cov, fun i => ref.separatesAt fit
      (patch_mem J P (faithful μ fit) (good i))⟩
  rintro ⟨D, good, cov, sep⟩
  have e := patches_generate J P (faithful μ fit) down D good cov
  refine ⟨_, (least_trace_iff fit down).mpr ⟨rfl, ?_,
    (patch_cover_iff _ _ _ down).mpr ⟨D, good, cov⟩⟩⟩
  rw [e] at sep ⊢
  apply generated_refinement fit
  rintro _ ⟨i, rfl⟩
  exact sep i

end Measured
end
end LocaleLean.Integration.EventTask
