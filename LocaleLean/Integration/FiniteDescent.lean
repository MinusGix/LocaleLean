/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.TaskRefinements

/-! # Finite descent for the trace test

If the trace family covers by finitely many good reports, it is
already fitted. In particular, a finite menu of whole answer plans
never requires a separate fittedness test. Finiteness of the answers to
each of infinitely many questions would not suffice.
-/

namespace LocaleLean.Integration
open SigmaValuation SigmaCompleteLattice TailLaw ReportFamily Conditioning
open SigmaSublocale (IsFitted)
noncomputable section
universe u v

namespace ReportFamily
variable {X : Type u} {B : Type v} [SigmaFrame X] [SigmaFrame B]
  {b : X →σ B} {S : Set B}

/-- Process one patch at a time. W still escapes Z. Add a patch to E
if the part of W in it is already below Z. Otherwise enter that patch,
intersecting the current old test with its trace. -/
private theorem finite_step (s : ReportFamily b S) {A Z : B} (a : A ∈ S) (bad : ¬ A ≤ Z)
    {R : Set B} (fin : R.Finite) (mem : R ⊆ S)
    (tr : ∀ D ∈ R, ∃ U, A ⊓ D = b U ⊓ D) :
    ∃ W E V, W ∈ S ∧ E ∈ S ∧ ¬ W ≤ Z ∧ W ≤ A ∧ W ≤ b V ∧ W ⊓ E ≤ Z ∧
      ∀ D ∈ R, b V ⊓ D ≤ A ⊔ E := by
  induction R, fin using Set.Finite.induction_on with
  | empty =>
    exact ⟨A, b ⊥, ⊤, a, s.old _, bad, le_rfl, by rw [b.map_top]; exact le_top,
      by rw [b.map_bot, inf_bot_eq]; exact bot_le, fun _ h => (Set.notMem_empty _ h).elim⟩
  | @insert D R _ _ ih =>
    have inc : R ⊆ insert D R := Set.subset_insert _ _
    obtain ⟨W, E, V, w, e, out, wa, wv, cap, loc⟩ :=
      ih (inc.trans mem) (fun _ d => tr _ (inc d))
    have d := mem (Set.mem_insert D R)
    by_cases seen : W ⊓ D ≤ Z
    · refine ⟨W, E ⊔ D, V, w, s.sup e d, out, wa, wv, by
        rw [inf_sup_left]; exact sup_le cap seen, ?_⟩
      rintro F (rfl | f)
      · exact inf_le_right.trans (le_sup_right.trans le_sup_right)
      exact (loc F f).trans (sup_le_sup_left le_sup_left _)
    obtain ⟨U, u⟩ := tr D (Set.mem_insert D R)
    refine ⟨W ⊓ D, E, V ⊓ U, s.inf w d, e, seen, inf_le_left.trans wa, ?_,
      (inf_le_inf_right _ inf_le_left).trans cap, ?_⟩
    · rw [b.map_inf]
      exact le_inf (inf_le_left.trans wv)
        ((inf_le_inf_right _ wa).trans (u.le.trans inf_le_left))
    rintro F (rfl | f) <;> rw [b.map_inf]
    · exact (inf_le_inf_right _ inf_le_right).trans
        (u.ge.trans (inf_le_left.trans le_sup_left))
    exact (inf_le_inf_right _ inf_le_left).trans (loc F f)

/-- Fittedness descends across a finite cover by reports on each of
which the new reports agree with old ones. -/
theorem separates_of_finite (bool : ComplementedLattice B) (s : ReportFamily b S)
    (sep : ∀ V, SeparatesAt S (b V)) {A : B} (a : A ∈ S)
    {R : Set B} (fin : R.Finite) (mem : R ⊆ S)
    (cover : ∀ L, (∀ D ∈ R, D ≤ L) → ⊤ ≤ L)
    (tr : ∀ D ∈ R, ∃ U, A ⊓ D = b U ⊓ D) : SeparatesAt S A := by
  intro Z bad
  obtain ⟨W, E, V, w, e, out, _, wv, cap, loc⟩ := finite_step s a bad fin mem tr
  obtain ⟨K, comp⟩ := bool.exists_isCompl W
  have ne : ¬ b V ≤ Z ⊔ K := by
    intro h
    have sub := comp.inf_left_le_of_le_sup_right h
    rw [inf_eq_right.mpr wv] at sub
    exact out sub
  obtain ⟨C, D, c, d, full, escape, cut⟩ := sep V _ ne
  obtain ⟨L, lc⟩ := bool.exists_isCompl (b V)
  have small : b V ≤ A ⊔ E := by
    have all := cover (A ⊔ E ⊔ L) (fun F f =>
      lc.le_sup_right_iff_inf_left_le.mpr ((inf_comm F _).le.trans (loc F f)))
    have sub := lc.inf_left_le_of_le_sup_right all
    rwa [top_inf_eq] at sub
  refine ⟨C ⊔ E, D ⊓ W, s.sup c e, s.inf d w, ?_,
    fun h => escape (comp.le_sup_right_iff_inf_left_le.mpr h), ?_⟩
  · rw [sup_comm C, ← sup_assoc]
    exact top_unique (full.ge.trans (sup_le_sup_right small _))
  rw [inf_sup_left, inf_right_comm]
  exact sup_le (comp.inf_left_le_of_le_sup_right cut) ((inf_le_inf_right _ inf_le_right).trans cap)

end ReportFamily

namespace EventTask
variable {B : Type u} [SigmaFrame B] {P S : Set B}

/-- Finitely many good events dominate all possible good events. -/
def FiniteMenu (P : Set B) : Prop :=
  ∃ R : Set B, R.Finite ∧ R ⊆ P ∧ ∀ D ∈ P, ∃ U ∈ R, D ≤ U

theorem finite_cover {X : Type v} [SigmaFrame X] {b : X →σ B} (s : ReportFamily b S)
    (menu : FiniteMenu P) (down : IsLowerSet P) (ok : Solves P S) :
    ∃ T : Set B, T.Finite ∧ T ⊆ S ∧ T ⊆ P ∧ ∀ L, (∀ D ∈ T, D ≤ L) → ⊤ ≤ L := by
  classical
  obtain ⟨R, fin, good, take⟩ := menu
  obtain ⟨W, cov, h⟩ := ok
  let f := fun (A : B) (i : ℕ) => if W i ≤ A then W i else ⊥
  let g := fun A => σSup (f A)
  refine ⟨g '' R, fin.image _, ?_, ?_, ?_⟩
  · rintro _ ⟨A, _, rfl⟩
    apply s.join
    intro i
    unfold f
    split
    · exact (h i).1
    simpa only [b.map_bot] using s.old ⊥
  · rintro _ ⟨A, a, rfl⟩
    refine down (σSup_le _ _ ?_) (good a)
    intro i
    dsimp [f]
    split
    · assumption
    exact bot_le
  intro L all
  rw [← cov]
  apply σSup_le
  intro i
  obtain ⟨A, a, le⟩ := take _ (h i).2
  refine le_trans ?_ (all _ ⟨A, a, rfl⟩)
  simpa only [f, ite_eq_left le] using le_σSup (f A) i

variable {X : Type u} [SigmaFrame X] {μ : SigmaValuation X} [IsFiniteValuation μ]
  (fit : IsFitted X)
local notation "H" => Hull μ fit
local notation "J" => embed μ fit

theorem finite_descent {P : Set H} (menu : FiniteMenu P) (down : IsLowerSet P)
    (ok : Solves P (traces J P)) : Refinement μ fit (traces J P) := by
  have s := trace_family J P
  obtain ⟨R, fin, mem, good, cov⟩ := finite_cover s menu down ok
  have sep (V) : SeparatesAt (traces J P) (J V) := by
    apply ((original fit μ).separatesAt fit ⟨V, rfl⟩).mono
    rintro _ ⟨U, rfl⟩
    exact s.old U
  apply Refinement.of_separates fit s
  intro A Z a _ bad
  exact separates_of_finite (hull_boolean fit) s sep a fin mem cov
    (fun D d => a _ (good d)) Z bad

theorem finite_least_iff {P : Set H} (menu : FiniteMenu P) (down : IsLowerSet P) :
    (∃ S, IsLeast {S | Refinement μ fit S ∧ Solves P S} S) ↔ Solves P (traces J P) := by
  rw [least_iff fit down]
  exact ⟨fun h => h.mono (fitCore_subset _),
    fun h => h.mono ((finite_descent fit menu down h).le_fitCore fit le_rfl)⟩

end EventTask
end
end LocaleLean.Integration
