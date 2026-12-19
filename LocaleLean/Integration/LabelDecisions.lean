/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/

import LocaleLean.Integration.FullTasks

/-! # Deciding each cell versus observing an integer

On the task asking for one member of a countable cover, the join of
the separate decision nuclei has an explicit formula. It tests for
a nonzero relatively old-open piece covered by finitely many members
inside each nonzero event. The cover can overlap.
-/

namespace LocaleLean.Integration.EventTask
open SigmaValuation SigmaCompleteLattice Conditioning TailLaw ReportFamily
open SigmaSublocale (IsFitted)
noncomputable section
universe u
variable {X B : Type u} [SigmaFrame X] [SigmaFrame B] (b : X →σ B) (f : ℕ → B)

/-- The task of certifying one of the listed events. -/
def oneMember : LowerSet B := ⟨menu f, menu_lower f⟩

/-- The task of certifying a finite union of the listed events. -/
def finiteUnion : LowerSet B := oneMember (partialSup f)

def separateDecisions : Nucleus (LowerSet B) :=
  taskNucleus b ⊔ ⨆ i, Nucleus.open (decideEvent (f i))

theorem separate_decide (i : ℕ) : separateDecisions b f (decideEvent (f i)) = ⊤ :=
  Nucleus.open_le_iff.mp
    ((le_iSup (fun j => Nucleus.open (decideEvent (f j))) i).trans le_sup_right)

theorem member_le_union : oneMember f ≤ finiteUnion f :=
  fun _ ⟨i, le⟩ => ⟨i + 1, le.trans (le_partialSup f (Nat.lt_succ_self i))⟩

/-- A known alternative does not enlarge the priority solution of a
task stable under adding that alternative. -/
theorem resolution_fixed {A K : B} (c : IsCompl A K) {Q : LowerSet B}
    (a : A ∈ Q) (add : ∀ D ∈ Q, D ⊔ A ∈ Q) :
    Nucleus.open (decideEvent A) (resolution b Q) ≤ resolution b Q := by
  intro D h
  have fixed : Nucleus.open (decideEvent A) (resolution b Q) ⊓
      decideEvent A ≤ resolution b Q := by
    rw [Nucleus.open_apply, himp_inf_self]
    exact inf_le_left
  have ok : D ⊓ K ∈ resolution b Q :=
    fixed ⟨(Nucleus.open (decideEvent A) (resolution b Q)).lower inf_le_left h,
      .inr (c.symm.disjoint.mono_left inf_le_right)⟩
  refine ⟨ok.1, fun E sub ne => ?_⟩
  by_cases hit : E ⊓ K = ⊥
  · refine ⟨⊤, ?_⟩
    rw [b.map_top, top_inf_eq]
    exact ⟨ne, Q.lower (c.symm.disjoint_left_iff.mp (disjoint_iff.mpr hit)) a⟩
  obtain ⟨V, nz, good⟩ := ok.2 _ (inf_le_inf_right K sub) hit
  refine ⟨V, fun e => nz (by rw [← inf_assoc, e, bot_inf_eq]), Q.lower ?_ (add _ good)⟩
  exact c.symm.le_sup_right_iff_inf_left_le.mpr (by rw [inf_assoc])

theorem union_fixed {i : ℕ} {K : B} (c : IsCompl (f i) K) :
    Nucleus.open (decideEvent (f i)) (resolution b (finiteUnion f)) ≤
      resolution b (finiteUnion f) := by
  refine resolution_fixed b c (member_le_union f ⟨i, le_rfl⟩) ?_
  rintro D ⟨n, le⟩
  exact ⟨max n (i+1), sup_le (le.trans (partialSup_mono f (le_max_left _ _)))
    (le_partialSup f ((Nat.lt_succ_self i).trans_le (le_max_right _ _)))⟩

variable {ν : SigmaValuation B} (faith : Random.IsFaithful ν) (bool : ComplementedLattice B)

include bool in
theorem absorb_finite {D : B} (good : D ∈ separateDecisions b f (oneMember f))
    (n : ℕ) {W : B} (le : W ≤ D ⊔ partialSup f n) :
    W ∈ separateDecisions b f (oneMember f) := by
  induction n generalizing W with
  | zero =>
    rw [partialSup_zero, sup_bot_eq] at le
    exact (separateDecisions b f _).lower le good
  | succ n ih =>
    obtain ⟨K, c⟩ := bool.exists_isCompl (f n)
    refine solve_split c (separate_decide b f n)
      ((separateDecisions b f).le_apply (show W ⊓ f n ∈ oneMember f from ⟨n, inf_le_right⟩))
      (ih ?_)
    rw [partialSup_succ, sup_comm (f n), ← sup_assoc] at le
    exact c.symm.le_sup_right_iff_inf_left_le.mp le

include faith bool in
theorem separate_formula :
    separateDecisions b f (oneMember f) = resolution b (finiteUnion f) := by
  let R := resolution b (finiteUnion f)
  have fixed : separateDecisions b f R ≤ R := by
    refine Nucleus.sup_fixed ((task_le_resolution b _).trans
      ((resolution b).idempotent _).le) (Nucleus.iSup_fixed fun i => ?_)
    obtain ⟨K, c⟩ := bool.exists_isCompl (f i)
    exact union_fixed b f c
  refine le_antisymm (((separateDecisions b f).monotone
    ((member_le_union f).trans (resolution b).le_apply)).trans fixed)
    (resolution_le_of_step b faith bool le_sup_left ⟨0, bot_le⟩ ?_)
  rintro U K c W yes ⟨n, le⟩
  apply absorb_finite b f bool yes n
  exact (show W ≤ W ⊓ b U ⊔ W ⊓ K by rw [← inf_sup_left, c.sup_eq_top, inf_top_eq]).trans
    (sup_le_sup_left le _)

/-- Some finite cut works on a nonzero relatively old-open part of each
nonzero event. No uniform bound on the cut is assumed. -/
def LocallyFiniteChoice : Prop :=
  ∀ E : B, E ≠ ⊥ → ∃ V, b V ⊓ E ≠ ⊥ ∧ ∃ n, b V ⊓ E ≤ partialSup f n

include faith bool in
theorem separate_iff :
    separateDecisions b f (oneMember f) = ⊤ ↔ LocallyFiniteChoice b f := by
  rw [separate_formula b f faith bool, eq_top_iff]
  exact ⟨fun h E ne => (h (show E ∈ (⊤ : LowerSet B) from trivial)).2 E le_rfl ne,
    fun h _ _ => ⟨⟨0, bot_le⟩, fun E _ ne => h E ne⟩⟩

def cells (a : Set ℕ →σ B) (i : ℕ) : B := a {i}

theorem cells_pure (a : Set ℕ →σ B) (i j : ℕ) :
    cells a j ∈ decideEvent (cells a i) := by
  by_cases eq : j = i
  · exact .inl (le_of_eq (congrArg _ eq))
  right
  apply disjoint_iff.mpr
  have empty : ({j} : Set ℕ) ⊓ {i} = ⊥ := Set.disjoint_singleton_right.mpr (Ne.symm eq) |>.eq_bot
  rw [cells, cells, ← a.map_inf, empty, a.map_bot]

theorem solves_cells (a : Set ℕ →σ B) (i : ℕ) :
    Solves (decideEvent (cells a i)) (labelReports b a) :=
  ⟨cells a, label_cover a, fun j => ⟨label_mem b a j, cells_pure a i j⟩⟩

theorem cells_le {S : Set B} (s : ReportFamily b S) (a : Set ℕ →σ B)
    (ok : ∀ i, Solves (decideEvent (cells a i)) S) : labelReports b a ⊆ S := by
  refine label_le b a s fun i => (contains_decision b s (K := a ({i}ᶜ)) ?_ (ok i)).1
  exact IsCompl.of_eq
    (by rw [cells, ← a.map_inf, inf_compl_eq_bot, a.map_bot])
    (by rw [cells, ← a.map_sup, sup_compl_eq_top, a.map_top])

/-- Require a decision for each individual good region. The family
of regions may be uncountable. -/
def decideEach (P : LowerSet B) : Nucleus (LowerSet B) :=
  taskNucleus b ⊔ ⨆ A : {A // A ∈ P}, Nucleus.open (decideEvent A.val)

theorem separate_le_decideEach {P : LowerSet B} (h : ∀ i, f i ∈ P) :
    separateDecisions b f ≤ decideEach b P :=
  sup_le_sup_left (iSup_le fun i =>
    le_iSup (fun A : {A // A ∈ P} => Nucleus.open (decideEvent A.val)) ⟨_, h i⟩) _

include faith bool in
/-- When good regions are closed under finite unions, even requiring
separate decisions of *all* of them forces exactly priority resolution
of the original task. -/
theorem decideEach_ideal {P : LowerSet B} (add : ∀ A ∈ P, ∀ D ∈ P, D ⊔ A ∈ P) :
    decideEach b P P = resolution b P := by
  have fixed : decideEach b P (resolution b P) ≤ resolution b P := by
    refine Nucleus.sup_fixed ((task_le_resolution b _).trans
      ((resolution b).idempotent _).le) (Nucleus.iSup_fixed fun A => ?_)
    obtain ⟨K, c⟩ := bool.exists_isCompl A.val
    exact resolution_fixed b c A.property (add _ A.property)
  refine le_antisymm (((decideEach b P).monotone (resolution b).le_apply).trans fixed) ?_
  by_cases zero : ⊥ ∈ P
  · refine resolution_le_of_step b faith bool le_sup_left zero ?_
    intro U K c W yes no
    obtain ⟨L, d⟩ := bool.exists_isCompl (W ⊓ K)
    have le : Nucleus.open (decideEvent (W ⊓ K)) ≤ decideEach b P :=
      (le_iSup (fun A : {A // A ∈ P} => Nucleus.open (decideEvent A.val))
        ⟨W ⊓ K, no⟩).trans le_sup_right
    refine solve_split d (Nucleus.open_le_iff.mp le)
      ((decideEach b P P).lower inf_le_right ((decideEach b P).le_apply no))
      ((decideEach b P P).lower (le_inf inf_le_left ?_) yes)
    apply c.symm.disjoint_left_iff.mp
    rw [disjoint_iff, inf_right_comm, d.inf_eq_bot]
  exact fun _ h => (zero h.1).elim

variable {μ : SigmaValuation X} [IsFiniteValuation μ] {fit : IsFitted X}
local notation "H" => Hull μ fit
local notation "J" => embed μ fit

def labelObserver (fit : IsFitted X) (a : Set ℕ →σ Hull μ fit) : Observer μ fit :=
  ⟨_, (label_decisions (embed μ fit) a).refinement fit⟩

theorem separate_le_iff (S : Observer μ fit) (f : ℕ → H) :
    separateDecisions J f ≤ logic S ↔ ∀ i, Solves (decideEvent (f i)) S.val := by
  simp only [separateDecisions, sup_le_iff, ← logic_bottom, logic_le_iff, bot_le, true_and,
    iSup_le_iff, Nucleus.open_le_iff, logic_top]

/-- For genuine observers the separate decisions always suffice. -/
theorem label_le_iff (S : Observer μ fit) (a : Set ℕ →σ H) :
    separateDecisions J (cells a) ≤ logic S ↔ labelObserver fit a ≤ S := by
  rw [separate_le_iff]
  exact ⟨cells_le J (S.property.family fit) a, fun le i => (solves_cells J a i).mono le⟩

theorem label_logic (a : Set ℕ →σ H) :
    logic (labelObserver fit a) = request fit (oneMember (cells a)) := by
  apply (least_iff_open _ _).mp
  refine ⟨⟨(labelObserver fit a).property,
    cells a, label_cover a, fun i => ⟨label_mem J a i, i, le_rfl⟩⟩, ?_⟩
  rintro S ⟨s, W, cov, ok⟩
  apply cells_le J (s.family fit)
  intro i
  refine ⟨W, cov, fun j => ⟨(ok j).1, ?_⟩⟩
  obtain ⟨k, sub⟩ := (ok j).2
  exact (decideEvent _).lower sub (cells_pure a i k)

/-- The larger frame of task nuclei detects an extra obstruction. -/
theorem label_separate_iff (a : Set ℕ →σ H) :
    separateDecisions J (cells a) = logic (labelObserver fit a) ↔
      LocallyFiniteChoice J (cells a) := by
  rw [← separate_iff J _ (faithful μ fit) (hull_boolean fit)]
  have le := (label_le_iff (labelObserver fit a) a).mpr le_rfl
  rw [← Nucleus.open_le_iff]
  refine ⟨fun h => (show Nucleus.open _ ≤ logic (labelObserver fit a) by
    rw [label_logic]; exact le_sup_right).trans h.ge, fun h => le_antisymm le ?_⟩
  rw [label_logic]
  exact sup_le le_sup_left h

theorem separate_representable_iff (a : Set ℕ →σ H) :
    (∃ S : Observer μ fit, separateDecisions J (cells a) = logic S) ↔
      LocallyFiniteChoice J (cells a) := by
  rw [← label_separate_iff]
  refine ⟨fun ⟨S, eq⟩ => le_antisymm ((label_le_iff _ a).mpr le_rfl) ?_,
    fun h => ⟨_, h⟩⟩
  exact (logic_le_iff.mpr ((label_le_iff S a).mp eq.le)).trans eq.ge

end
end LocaleLean.Integration.EventTask
