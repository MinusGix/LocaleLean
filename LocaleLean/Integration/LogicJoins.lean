/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/

import LocaleLean.Integration.ScatteredTasks

/-! # Exactly when the task embedding preserves all joins

We take joins of task nuclei in the interval above the original
observer. The criterion needs no countable basis assumption.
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

section
variable {n : Nucleus (LowerSet (Hull μ fit))} {P : LowerSet (Hull μ fit)}
  {D W K : Hull μ fit} {U : X}

theorem two_reports {S : Observer μ fit} (le : logic S ≤ n)
    {A B : H} (a : A ∈ S.val) (b : B ∈ S.val)
    (cover : D ≤ A ⊔ B) (left : A ⊓ D ∈ (n P : LowerSet H)) (right : B ⊓ D ∈ (n P : LowerSet H)) :
    D ∈ (n P : LowerSet H) := by
  apply (show n (n P) ≤ n P from (n.idempotent P).le)
  apply le (n P)
  apply (logic_iff S (n P) D).mpr
  rw [sup_eq_σSup] at cover
  refine ⟨_, cover, ?_⟩
  rintro (_ | i)
  · exact ⟨a, left⟩
  exact ⟨b, right⟩

/-- Any old test on which T solves the task misses W inside T. -/
private def Avoids (R : LowerSet H) (D W T : H) : Prop :=
  ∀ V, T ⊓ J V ⊓ D ∈ R → T ⊓ J V ⊓ W = ⊥

private def preserves (R : LowerSet H) (D W : H) : Set H :=
  {A | ∀ T, Avoids R D W T → Avoids R D W (T ⊓ A)}

private theorem preserves_family (R : LowerSet H) (D W : H) :
    ReportFamily J (preserves R D W) := by
  refine ⟨fun U T h V ok => ?_, fun {A B} a b T h => ?_, fun f good T h V ok => ?_⟩
  · rw [inf_assoc T (J U), ← map_inf] at ok ⊢
    exact h _ ok
  · rw [← inf_assoc]
    exact b _ (a _ h)
  rw [SigmaFrame.inf_σSup_eq, SigmaFrame.σSup_inf_eq, SigmaFrame.σSup_inf_eq] at ok ⊢
  exact bot_unique (σSup_le _ _ fun i =>
    (good i _ h V (R.lower (le_σSup (fun j => T ⊓ f j ⊓ J V ⊓ D) i) ok)).le)

private theorem preserves_step (done : J U ⊓ D ∈ (n P : LowerSet H)) (c : IsCompl (J U) K)
    (all : ∀ Z ≤ W, ∃ V, J V ⊓ (D ⊓ K) = Z)
    {S : Observer μ fit} (le : logic S ≤ n) :
    S.val ⊆ preserves (n P) D W := by
  intro A a T h V ok
  obtain ⟨L, eq⟩ := all (A ⊓ J V ⊓ W) inf_le_right
  have sub : T ⊓ J L ⊓ D ≤ (A ⊓ J V) ⊔ J U := by
    apply c.symm.le_sup_right_iff_inf_left_le.mpr
    rw [inf_assoc (T ⊓ _), inf_assoc T, eq]
    exact inf_le_right.trans inf_le_left
  have s := S.property.family fit
  have good : T ⊓ J L ⊓ D ∈ n P := by
    refine two_reports le (s.inf a (s.old V)) (s.old U) sub ?_
      ((n P).lower (inf_le_inf_left _ inf_le_right) done)
    apply (n P).lower _ ok
    exact le_inf (le_inf (le_inf (inf_le_right.trans (inf_le_left.trans inf_le_left))
      (inf_le_left.trans inf_le_left)) (inf_le_left.trans inf_le_right))
      (inf_le_right.trans inf_le_right)
  have incl : A ⊓ J V ⊓ W ≤ J L := eq.ge.trans inf_le_left
  rw [inf_assoc T A, inf_assoc T]
  exact bot_unique ((le_inf (le_inf inf_le_left (inf_le_right.trans incl))
    (inf_le_right.trans inf_le_right)).trans (h L good).le)

private theorem avoids_top (max : ∀ V, J V ⊓ D ∈ (n P : LowerSet H) → J V ≤ J U)
    (c : IsCompl (J U) K) (sub : W ≤ D ⊓ K) : Avoids (n P) D W ⊤ := by
  intro V ok
  rw [top_inf_eq] at ok ⊢
  exact bot_unique ((inf_le_inf (max _ ok) (sub.trans inf_le_right)).trans c.inf_eq_bot.le)

theorem FullPieces.logic_le (h : FullPieces J) (old : taskNucleus J ≤ n)
    {C : Set (Observer μ fit)} (le : ∀ S ∈ C, logic S ≤ n) :
    logic (sSup C) ≤ n := by
  intro P D d
  obtain ⟨A, cov, ok⟩ := (logic_iff (sSup C) P D).mp d
  have bot : ⊥ ∈ P := P.lower bot_le (ok 0).2
  obtain ⟨U, done, max⟩ := old_part J (faithful μ fit) old bot D
  obtain ⟨K, c⟩ := (hull_boolean fit).exists_isCompl (J U)
  by_cases ne : D ⊓ K = ⊥
  · exact (n P).lower (le_inf (c.symm.disjoint_left_iff.mp (disjoint_iff.mpr ne)) le_rfl) done
  obtain ⟨W, sub, nz, full⟩ := h _ ne
  have keep : (sSup C).val ⊆ preserves (n P) D W := by
    rw [Observer.join_reports]
    apply generated_le (preserves_family _ _ _)
    rintro F ⟨_, ⟨S, s, rfl⟩, mem⟩
    exact preserves_step done c full (le S s) mem
  have miss (i) : A i ⊓ W = ⊥ := by
    have avoid := keep (ok i).1 ⊤ (avoids_top max c sub)
    rw [top_inf_eq] at avoid
    simpa only [(J).map_top, inf_top_eq] using
      avoid ⊤ (by rw [(J).map_top, inf_top_eq]; exact n.le_apply (ok i).2)
  have z : σSup A ⊓ W = ⊥ := by
    rw [SigmaFrame.σSup_inf_eq]
    exact bot_unique (σSup_le _ _ fun i => (miss i).le)
  exact (nz ((inf_eq_right.mpr ((sub.trans inf_le_left).trans cov)).symm.trans z)).elim
end

theorem FullPieces.logic_sSup (h : FullPieces J) (C : Set (Observer μ fit)) :
    logic (sSup C) = taskNucleus J ⊔ sSup (logic '' C) := by
  refine le_antisymm (h.logic_le le_sup_left fun S s =>
    (le_sSup (Set.mem_image_of_mem _ s)).trans le_sup_right) (sup_le ?_ (sSup_le ?_))
  · rw [← logic_bottom, logic_le_iff]
    exact bot_le
  rintro _ ⟨S, s, rfl⟩
  exact logic_le_iff.mpr (le_sSup s)

/-- A single two-sided decision is represented by its open request. -/
theorem decision_observer (A : H) :
    ∃ S : Observer μ fit, logic S = request fit (decideEvent A) := by
  obtain ⟨K, c⟩ := (hull_boolean fit).exists_isCompl A
  let R : Set H := {A, K}
  have a : A ∈ generated J R := subset_generated _ _ (Set.mem_insert _ _)
  have k : K ∈ generated J R := subset_generated _ _ (Set.mem_insert_of_mem _ rfl)
  have ref : Refinement μ fit (generated J R) := by
    apply generated_of_decisions fit
    rintro _ (rfl | (rfl : _ = K))
    · exact ⟨_, k, c⟩
    exact ⟨_, a, c.symm⟩
  refine ⟨⟨_, ref⟩, (least_iff_open _ _).mp ⟨⟨ref, ?_⟩, ?_⟩⟩
  · obtain ⟨W, cov, ok⟩ := either_solves c.sup_eq_top a k
    exact ⟨W, cov, fun i => ⟨(ok i).1, (ok i).2.imp id (fun le =>
      (c.disjoint_left_iff.mpr le))⟩⟩
  rintro T ⟨t, ok⟩
  obtain ⟨a', k'⟩ := contains_decision J (t.family fit) c ok
  apply generated_le (t.family fit)
  rintro _ (rfl | (rfl : _ = K))
  · exact a'
  exact k'

theorem joins_iff_fullPieces :
    (∀ C : Set (Observer μ fit),
      logic (sSup C) = taskNucleus J ⊔ sSup (logic '' C)) ↔ FullPieces J := by
  refine ⟨fun all => ?_, fun h => h.logic_sSup⟩
  choose F eq using fun U => decision_observer (J U)
  apply resolution_representable_iff.mp
  refine ⟨sSup (Set.range F), ?_⟩
  rw [all, resolution_eq J (faithful μ fit) (hull_boolean fit)]
  refine le_antisymm (sup_le le_sup_left (iSup_le fun U => ?_))
    (sup_le le_sup_left (sSup_le ?_))
  · have le : Nucleus.open (decideEvent (J U)) ≤ logic (F U) := by rw [eq]; exact le_sup_right
    exact (le.trans (le_sSup (Set.mem_image_of_mem _ (Set.mem_range_self U)))).trans le_sup_right
  rintro _ ⟨_, ⟨U, rfl⟩, rfl⟩
  rw [eq]
  exact sup_le_sup_left (le_iSup (fun V => Nucleus.open (decideEvent (J V))) U) _

/-- Each step decides just one more event. The supremum of the
resulting nuclei is the join of the separate decisions. -/
theorem decision_chain (f : ℕ → H) :
    ∃ S : ℕ → Observer μ fit, Monotone S ∧ S 0 = ⊥ ∧
      (∀ n, logic (S (n+1)) = logic (S n) ⊔ Nucleus.open (decideEvent (f n))) ∧
      (⨆ n, logic (S n)) = separateDecisions J f := by
  choose F eq using fun i => decision_observer (f i)
  let S : ℕ → Observer μ fit := Nat.rec ⊥ (fun i T => F i ⊔ T)
  have step (i) : logic (S (i+1)) = logic (S i) ⊔ Nucleus.open (decideEvent (f i)) :=
    change_base (eq i) (S i)
  refine ⟨S, monotone_nat_of_le_succ fun i => show S i ≤ F i ⊔ S i from le_sup_right, rfl,
    step, le_antisymm (iSup_le ?_) (sup_le ?_ (iSup_le ?_))⟩
  · intro n
    induction n with
    | zero => exact (logic_bottom (μ := μ) (fit := fit)).le.trans le_sup_left
    | succ n ih =>
      rw [step]
      exact sup_le ih (Nucleus.open_le_iff.mpr (separate_decide J f n))
  · exact (logic_bottom (μ := μ) (fit := fit)).ge.trans (le_iSup (fun i => logic (S i)) 0)
  intro i
  refine le_trans ?_ (le_iSup (fun k => logic (S k)) (i+1))
  rw [step]
  exact le_sup_right

theorem label_chain (a : Set ℕ →σ H) :
    ∃ S : ℕ → Observer μ fit, Monotone S ∧
      (⨆ n, S n) = labelObserver fit a ∧ (⨆ n, logic (S n)) = separateDecisions J (cells a) := by
  obtain ⟨S, mono, _, _, eq⟩ := decision_chain (cells a)
  refine ⟨S, mono, ?_, eq⟩
  apply eq_of_forall_ge_iff
  intro T
  rw [← label_le_iff, ← eq, iSup_le_iff, iSup_le_iff]
  exact forall_congr' fun i => logic_le_iff.symm

theorem FullPieces.logic_iSup (h : FullPieces J) {ι : Type*} [Nonempty ι]
    (S : ι → Observer μ fit) :
    logic (⨆ i, S i) = ⨆ i, logic (S i) := by
  obtain ⟨j⟩ := ‹Nonempty ι›
  refine le_antisymm (h.logic_le ?_ ?_) (iSup_le fun i => logic_le_iff.mpr (le_iSup S i))
  · rw [← logic_bottom]
    exact (logic_le_iff.mpr (bot_le : ⊥ ≤ S j)).trans (le_iSup (fun i => logic (S i)) j)
  rintro _ ⟨i, rfl⟩
  exact le_iSup (fun i => logic (S i)) i

theorem chains_iff_fullPieces (basis : Certification.HasBasis X) :
    (∀ S : ℕ → Observer μ fit, Monotone S →
      logic (⨆ i, S i) = ⨆ i, logic (S i)) ↔ FullPieces J := by
  refine ⟨fun all => ?_, fun h S _ => h.logic_iSup S⟩
  apply (all_labels_iff basis (show (0 : ℝ) < 1 by norm_num)).mp
  intro a _
  obtain ⟨S, mono, _, eq⟩ := label_chain a
  exact ⟨_, eq.symm.trans (all S mono).symm⟩

end
end LocaleLean.Integration.EventTask
