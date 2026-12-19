/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/

import LocaleLean.Integration.RemovalSize

/-! # The order of solutions compared by their removals

Compare successful observers by reverse inclusion of the families
of sublocales they remove. This coarser order has the full cofinal
type of eventual domination even when the alarms are only open.
-/

open scoped ENNReal
namespace LocaleLean.Integration.EventTask
open SigmaCompleteLattice SigmaValuation Conditioning TailLaw ReportFamily Filter
open SigmaSublocale (IsFitted)
noncomputable section
universe u
variable {X : Type u} [SigmaFrame X] {μ : SigmaValuation X} [IsFiniteValuation μ]
    {fit : IsFitted X} {P : LowerSet (Hull μ fit)}
local notation "H" => Hull μ fit
local notation "J" => embed μ fit
local notation "M" => mass μ fit

def RemovesFewer {B : Type u} [SigmaFrame B] (b : X →σ B) (A : Set B → Prop)
    (S T : {S // A S}) : Prop :=
  ∀ Z, Removes b Z T.val → Removes b Z S.val

def Budget (fit : IsFitted X) (P : LowerSet (Hull μ fit)) (ε : ℝ) (S : Set H) : Prop :=
  ∃ a : Set ℕ →σ H, S = labelReports J a ∧ Search.mean M a < ENNReal.ofReal ε ∧
    Sufficient P a

theorem Budget.label {ε : ℝ} {S : Set H} (h : Budget fit P ε S) :
    ByLabel J (P : Set H) S :=
  let ⟨a, e, _, ok⟩ := h
  ⟨a, e, ok⟩

/-- Bound the removals of an arbitrarily cheap solution using a
prescribed sequence of good events. -/
theorem protect_menu (possible : Solves (P : Set H) Set.univ)
    (add : ∀ A ∈ P, ∀ D ∈ P, D ⊔ A ∈ P) {ε : ℝ} (pos : 0 < ε)
    (W : ℕ → H) (ok : ∀ i, W i ∈ P) :
    ∃ S, Budget fit P ε S ∧ ∀ Z, Removes J Z S → ∀ i, W i ∈ avoids J Z := by
  obtain ⟨V, cov, good⟩ := possible
  choose D c using fun i => (hull_boolean fit).exists_isCompl (V i ⊔ W i)
  let C i : Clopen H := ⟨_, D i, c i⟩
  have cover : σSup (fun i => (C i).elt) = ⊤ :=
    top_unique (cov.ge.trans (σSup_le _ _ fun i => (show V i ≤ (C i).elt from
      le_sup_left).trans (le_σSup (fun j => (C j).elt) i)))
  have lab : ByLabel J (P : Set H) (labelReports J (Search.firstAnswer C cover)) := by
    refine ⟨_, rfl, fun i => ?_⟩
    rw [Search.firstAnswer_eq]
    exact P.lower inf_le_left (add _ (ok i) _ (good i).2)
  obtain ⟨a, cost, yes, _, same⟩ := cheap_same_removals lab add pos
  exact ⟨_, ⟨a, rfl, cost, yes⟩, fun Z rem i =>
    (avoids J Z).lower le_sup_right (((first_removes C cover).mp ((same Z).mp rem)) i)⟩

/-- A solution always removes the obstruction of a single countable
menu of good closed answers. -/
theorem ClosedAnswers.menu (h : ClosedAnswers J P) {S : Set H}
    (s : ReportFamily J S) (ok : Solves (P : Set H) S) :
    ∃ W : ℕ → H, (∀ i, W i ∈ P) ∧ ClosedAnswers J (oneMember W) ∧
      Solves (oneMember W : Set H) S ∧
      Removes J (obstruction J (oneMember W) ⊤) S := by
  obtain ⟨D, cov, good⟩ := ok
  choose U W c le mem using fun i => h (D i) (good i).2
  have closed : ClosedAnswers J (oneMember W) := by
    rintro F ⟨i, sub⟩
    exact ⟨_, _, c i, sub, i, le_rfl⟩
  have a : Solves (oneMember W : Set H) S :=
    ⟨D, cov, fun i => ⟨(good i).1, i, le i⟩⟩
  exact ⟨W, mem, closed, a, closed.removes s a⟩

/-- This comparison applies to the whole class of fitted solvers,
the sufficient labels under a budget, and every intermediate class. -/
theorem ClosedAnswers.removal_order (h : ClosedAnswers J P)
    (basis : Certification.HasBasis X) {v : ℕ → ℕ → H}
    (task : ∀ D, D ∈ P ↔ ∀ k, ∃ n, D ≤ v k n) (mono : ∀ k, Monotone (v k))
    (rows : ∀ k, ⊤ ∈ saturate J (oneMember (v k))) (nz : obstruction J P ⊤ ≠ ⊥)
    {ε : ℝ} (pos : 0 < ε) {A : Set H → Prop}
    (valid : ∀ S, A S → ReportFamily J S ∧ Solves (P : Set H) S)
    (accept : ∀ S, Budget fit P ε S → A S) :
    TukeyEquiv (RemovesFewer J A) Dominates := by
  have possible := increasing_feasible task mono rows
  have add : ∀ F ∈ P, ∀ D ∈ P, D ⊔ F ∈ P := by
    intro F hF D hD
    apply (task _).mpr
    intro k
    obtain ⟨n, a⟩ := (task _).mp hF k
    obtain ⟨m, d⟩ := (task _).mp hD k
    exact ⟨max m n, sup_le (d.trans (mono _ (le_max_left _ _)))
      (a.trans (mono _ (le_max_right _ _)))⟩
  have p := (task ⊥).mpr fun _ => ⟨0, bot_le⟩
  have fails : ⊤ ∉ resolution J P := fun ok => nz
    ((resolution_iff_empty (faithful μ fit) (hull_boolean fit) p).mp ok)
  choose W good closed ok rem using fun s : Subtype A =>
    h.menu (valid _ s.property).1 (valid _ s.property).2
  choose g bound using fun s => Slow.bound_menu task mono (good s)
  have protect (V : ℕ → H) (yes : ∀ i, V i ∈ P) :
      ∃ s : Subtype A, ∀ Z, Removes J Z s.val → ∀ i, V i ∈ avoids J Z := by
    obtain ⟨S, b, test⟩ := protect_menu possible add pos V yes
    exact ⟨⟨S, accept S b⟩, test⟩
  constructor
  · choose U mem all using Slow.maximal_menu (faithful μ fit) task mono
    choose T test using fun f => protect (U f) (mem f)
    refine ⟨g, T, fun s f dom Z a => ?_⟩
    have le : oneMember (W s) ≤ avoids J Z := by
      rintro D ⟨i, sub⟩
      obtain ⟨j, inside⟩ := all f _ (good s i)
        (((bound s i).and dom).mono fun k h => h.1.trans (mono k h.2))
      exact (avoids J Z).lower (sub.trans inside) (test f _ a j)
    obtain ⟨D, cov, yes⟩ := ok s
    exact removes_of_solves (faithful μ fit) (hull_boolean fit) fit (valid _ s.property).1
      ⟨D, cov, fun i => ⟨(yes i).1, le (yes i).2⟩⟩
  obtain ⟨K, slow⟩ := Slow.force (faithful μ fit) (hull_boolean fit) basis task mono rows fails
  choose E yes live need using slow
  choose T test using fun f => protect (fun _ => E f) (fun _ => yes f)
  refine ⟨T, fun s => Slow.read K (g s), fun f s le => ?_⟩
  have z : ⊥ ∈ oneMember (W s) := ⟨0, bot_le⟩
  have r : E f ∈ resolution J (oneMember (W s)) := by
    rw [(closed s).resolved z]
    exact test f _ (le _ (rem s)) 0
  obtain ⟨V, hit, i, sub⟩ := r.2 _ le_rfl (live f)
  exact need _ _ hit _ ((bound s i).mono fun _ h => sub.trans h)

theorem deadline_order (basis : Certification.HasBasis X)
    {U : ℕ → ℕ → X} (task : ∀ D, D ∈ P ↔ On U J D)
    (anti : ∀ k, Antitone (U k)) (rows : ∀ k, Deadlines SigmaFrameHom.id (U k))
    (nz : obstruction J P ⊤ ≠ ⊥)
    {ε : ℝ} (pos : 0 < ε) {A : Set H → Prop}
    (valid : ∀ S, A S → ReportFamily J S ∧ Solves (P : Set H) S)
    (accept : ∀ S, Budget fit P ε S → A S) :
    TukeyEquiv (RemovesFewer J A) Dominates := by
  obtain ⟨_, t, m, r⟩ := deadline_regions task anti rows
  exact (deadline_closed task).removal_order basis t m r nz pos valid accept

end
end LocaleLean.Integration.EventTask
