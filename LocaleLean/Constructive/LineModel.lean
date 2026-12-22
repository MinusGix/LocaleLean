/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import Mathlib.Topology.Metrizable.Basic
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.Sets.Opens
import Mathlib.Analysis.Normed.Module.Convex

/-! # Fitted without listed propositions: sheaves on the real line

The one-point space is fitted if every proposition is listed, and with countable multiple choice the
converse holds (`isFitted_truth_iff_allListed`). This file explains why the converse needs
some choice. It looks at the logic of sheaves on a topological space `T`. There a proposition is
an open of `T`, a statement holds locally, and choice fails in general.

The two statements are translated by hand, in the usual way (Kripke–Joyal semantics):

* `ForcesListed U P`: over `U`, the proposition `P` is listed;
* `ForcesRegular U P`: over `U`, the proposition `P` is a regular open of the point.

Over a metrizable space every proposition is regular (`forcesRegular`), so there the one-point space
is fitted. Over the real line only truth and falsity are listed (`eq_bot_or_eq_top`), so not every
proposition is (`line_model`).

This file uses classical logic. That the translation is correct is standard, but it is not
proved here.
-/

open TopologicalSpace

namespace Constructive.LineModel
variable {T : Type*} [TopologicalSpace T]

/-- Over `U`, the proposition `P` is generated from truth and falsity. -/
inductive ForcesListed : Opens T → Opens T → Prop
  | top {U P : Opens T} : U ≤ P → ForcesListed U P
  | bot {U P : Opens T} : U ⊓ P = ⊥ → ForcesListed U P
  | inf {U P Q R : Opens T} : ForcesListed U P → ForcesListed U Q → U ⊓ R = U ⊓ (P ⊓ Q) →
      ForcesListed U R
  | sup {U P : Opens T} (f : ℕ → Opens T) : (∀ n, ForcesListed U (f n)) →
      U ⊓ P = U ⊓ ⨆ n, f n → ForcesListed U P
  | glue {U P : Opens T} (V : T → Opens T) : (∀ x ∈ U, x ∈ V x ∧ V x ≤ U) →
      (∀ x ∈ U, ForcesListed (V x) P) → ForcesListed U P

/-- Over `U`, some proposition excludes `V` and holds unless `P` does. -/
def ForcesWellInside (U V P : Opens T) : Prop :=
  ∀ x ∈ U, ∃ N : Opens T, x ∈ N ∧ N ≤ U ∧ ∃ W : Opens T, N ⊓ (V ⊓ W) = ⊥ ∧ N ≤ W ⊔ P

/-- Over `U`, the proposition `X` can be reached from those well inside `P`. -/
inductive ForcesJoins (P : Opens T) : Opens T → Opens T → Prop
  | base {U X : Opens T} : ForcesWellInside U X P → ForcesJoins P U X
  | join {U X : Opens T} (f : ℕ → Opens T) : (∀ n, ForcesJoins P U (f n)) →
      U ⊓ X ≤ ⨆ n, f n → ForcesJoins P U X
  | glue {U X : Opens T} (V : T → Opens T) : (∀ x ∈ U, x ∈ V x ∧ V x ≤ U) →
      (∀ x ∈ U, ForcesJoins P (V x) X) → ForcesJoins P U X

/-- Over `U`, the proposition `P` is a regular open of the point. -/
def ForcesRegular (U P : Opens T) : Prop := ForcesJoins P U P

/-- **Over a metrizable space every proposition is regular.** -/
theorem forcesRegular [MetrizableSpace T] (U P : Opens T) : ForcesRegular U P := by
  let _ := metrizableSpaceMetric T
  obtain ⟨F, closed, sub, union, -⟩ := P.isOpen.exists_iUnion_isClosed
  choose V open' lo hi using fun n => normal_exists_closure_subset (closed n) P.isOpen (sub n)
  refine ForcesJoins.join (fun n => ⟨V n, open' n⟩) (fun n => .base fun x hx => ?_) ?_
  · refine ⟨U, hx, le_rfl, ⟨(closure (V n))ᶜ, isClosed_closure.isOpen_compl⟩, ?_, fun y _ => ?_⟩
    · refine le_bot_iff.mp fun y hy => hy.2.2 (subset_closure hy.2.1)
    · by_cases h : y ∈ closure (V n)
      exacts [.inr (hi n h), .inl h]
  · intro x hx
    have h : x ∈ ⋃ n, F n := by rw [union]; exact hx.2
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp h
    exact Opens.mem_iSup.mpr ⟨n, lo n hn⟩

/-- Over a locally connected space, a listed proposition is constant on each connected open. -/
theorem ForcesListed.constant [LocallyConnectedSpace T] {U P : Opens T} (h : ForcesListed U P) :
    ∀ C : Opens T, C ≤ U → IsPreconnected (C : Set T) → (∃ x ∈ C, x ∈ P) → C ≤ P := by
  induction h with
  | top h => exact fun C hC _ _ => hC.trans h
  | bot h =>
    rintro C hC _ ⟨x, hx, hP⟩
    exact (h.le ⟨hC hx, hP⟩ : x ∈ (⊥ : Opens T)).elim
  | inf _ _ e ih ih' =>
    rintro C hC con ⟨x, hx, hR⟩ y hy
    have k := e.le ⟨hC hx, hR⟩
    exact (e.ge ⟨hC hy, ih C hC con ⟨x, hx, k.2.1⟩ hy, ih' C hC con ⟨x, hx, k.2.2⟩ hy⟩).2
  | sup f _ e ih =>
    rintro C hC con ⟨x, hx, hP⟩ y hy
    obtain ⟨n, hn⟩ := Opens.mem_iSup.mp (e.le ⟨hC hx, hP⟩).2
    exact (e.ge ⟨hC hy, Opens.mem_iSup.mpr ⟨n, ih n C hC con ⟨x, hx, hn⟩ hy⟩⟩).2
  | @glue U P V cov _ ih =>
    rintro C hC con ⟨x, hx, hP⟩
    by_contra no
    obtain ⟨y, hy, hy'⟩ := Set.not_subset.mp no
    -- Each point of `C` outside `P` has a neighbourhood that misses `P`.
    have away : ∀ z ∈ (C : Set T), z ∉ P → z ∈ interior (P : Set T)ᶜ := by
      intro z hz hzP
      obtain ⟨N, hN, openN, hzN, conN⟩ := locallyConnectedSpace_iff_subsets_isOpen_isConnected.mp
        ‹_› z (V z) ((V z).isOpen.mem_nhds (cov z (hC hz)).1)
      refine mem_interior.mpr ⟨N, fun t ht htP => hzP ?_, openN, hzN⟩
      exact ih z (hC hz) ⟨N, openN⟩ hN conN.isPreconnected ⟨t, ht, htP⟩ hzN
    obtain ⟨t, -, ht, ht'⟩ := con P (interior (P : Set T)ᶜ) P.isOpen isOpen_interior
      (fun z hz => or_iff_not_imp_left.mpr (away z hz)) ⟨x, hx, hP⟩ ⟨y, hy, away y hy hy'⟩
    exact interior_subset ht' ht

/-- Over a connected and locally connected space only truth and falsity are listed. -/
theorem eq_bot_or_eq_top [LocallyConnectedSpace T] [PreconnectedSpace T] {P : Opens T}
    (h : ForcesListed ⊤ P) : P = ⊥ ∨ P = ⊤ := by
  by_cases k : ∃ x, x ∈ P
  · obtain ⟨x, hx⟩ := k
    exact .inr (top_unique (h.constant ⊤ le_rfl isPreconnected_univ ⟨x, trivial, hx⟩))
  · exact .inl (le_bot_iff.mp fun x hx => k ⟨x, hx⟩)

local instance : LocallyConnectedSpace ℝ :=
  locallyConnectedSpace_of_connected_bases (fun x r => Metric.ball x r) (fun _ r => 0 < r)
    (fun _ => Metric.nhds_basis_ball) fun x r _ => (convex_ball x r).isPreconnected

/-- **Over the real line every proposition is regular, but not every proposition is listed.** -/
theorem line_model : (∀ U P : Opens ℝ, ForcesRegular U P) ∧
    ∃ P : Opens ℝ, ¬ ForcesListed ⊤ P := by
  refine ⟨forcesRegular, ⟨Set.Iio 0, isOpen_Iio⟩, fun h => ?_⟩
  rcases eq_bot_or_eq_top h with e | e
  · exact (e.le (show (-1 : ℝ) < 0 by norm_num) : (-1 : ℝ) ∈ (⊥ : Opens ℝ)).elim
  · exact lt_irrefl (0 : ℝ) (e.ge (Set.mem_univ 0))

end Constructive.LineModel
