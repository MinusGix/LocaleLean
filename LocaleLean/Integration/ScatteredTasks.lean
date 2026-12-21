/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/

import LocaleLean.Integration.LabelDecisions
import LocaleLean.Integration.DeadlineIndex

/-! # When countably many separate decisions suffice for an integer

For a countably based old observer the exact criterion for *every*
integer is relative openness of some atom in each nonzero event.
Failure has witnesses with arbitrarily small mean.
-/

open scoped ENNReal
namespace LocaleLean.Integration.EventTask
open SigmaValuation SigmaCompleteLattice Conditioning TailLaw ReportFamily
open SigmaSublocale (IsFitted)
noncomputable section
universe u
variable {X B : Type u} [SigmaFrame X] [SigmaFrame B]
  {ν : SigmaValuation B} [IsFiniteValuation ν]
  (faith : Random.IsFaithful ν) (bool : ComplementedLattice B)

/-- The set A still has arbitrarily small positive pieces inside
every nonempty member of the given countable list. -/
def SmallParts (ν : SigmaValuation B) (W : ℕ → B) (A : B) : Prop :=
  ∀ i, W i ≠ ⊥ → ∀ r : ℝ, 0 < r →
    ∃ D, D ≤ A ∧ D ≤ W i ∧ D ≠ ⊥ ∧ (ν D).toReal < r

variable {W : ℕ → B}

theorem SmallParts.shrink {A : B} (h : SmallParts ν W A) {δ : ℝ} (pos : 0 < δ) :
    ∃ U, U ≤ A ∧ (ν U).toReal < δ ∧ SmallParts ν W U := by
  let P (n : ℕ) (V : B) := W n.unpair.1 ≠ ⊥ →
    V ≤ A ∧ V ≤ W n.unpair.1 ∧ V ≠ ⊥ ∧ (ν V).toReal < 1 / (n.unpair.2 + 1 : ℝ)
  have possible (n : ℕ) (r : ℝ) (hr : 0 < r) : ∃ V, (ν V).toReal < r ∧ P n V := by
    by_cases ne : W n.unpair.1 = ⊥
    · exact ⟨⊥, by simpa using hr, fun nz => (nz ne).elim⟩
    obtain ⟨V, le, sub, nz, cost⟩ := h _ ne (min r (1 / (n.unpair.2 + 1 : ℝ)))
      (lt_min hr (by positivity))
    exact ⟨V, (lt_min_iff.mp cost).1, fun _ => ⟨le, sub, nz, (lt_min_iff.mp cost).2⟩⟩
  obtain ⟨U, small, ok⟩ := ObservationFiltration.small_union (μ := ν) pos P possible
  refine ⟨U ⊓ A, inf_le_right, (ENNReal.toReal_mono (ν.measure_ne_top _)
    (ν.mono inf_le_left)).trans_lt small, fun i ne r hr => ?_⟩
  obtain ⟨m, bound⟩ := exists_nat_one_div_lt hr
  obtain ⟨V, le, good⟩ := ok (Nat.pair i m)
  simp only [P, Nat.unpair_pair] at good
  obtain ⟨sub, inside, nz, tiny⟩ := good ne
  exact ⟨V, le_inf le sub, inside, nz, tiny.trans bound⟩

theorem SmallParts.sequence (h : SmallParts ν W ⊤) {ε : ℝ} (pos : 0 < ε) :
    ∃ U : ℕ → B, Antitone U ∧ (∑' n, ν (U n)) < ENNReal.ofReal ε ∧
      ∀ n, (ν (U n)).toReal < 1 / (n + 1 : ℝ) ∧ SmallParts ν W (U n) := by
  let S := {A // SmallParts ν W A}
  have step (n : ℕ) (A : S) :
      ∃ U : S, U ≤ A ∧ (ν U.val).toReal < 1 / (n + 1 : ℝ) := by
    obtain ⟨U, le, cost, ok⟩ := A.property.shrink (δ := 1 / (n + 1 : ℝ)) (by positivity)
    exact ⟨⟨U, ok⟩, le, cost⟩
  choose shrinkOne sub cost using step
  let f : ℕ → S := Nat.rec ⟨⊤, h⟩ shrinkOne
  have anti : Antitone f := antitone_nat_of_succ_le fun n => sub n (f n)
  let P (V : B) := ∃ i, (f i).val = V
  have meet : ∀ A D, P A → P D → P (A ⊓ D) := by
    rintro _ _ ⟨i, rfl⟩ ⟨j, rfl⟩
    rcases le_total i j with le | le
    · exact ⟨j, (inf_eq_right.mpr (show (f j).val ≤ (f i).val from anti le)).symm⟩
    exact ⟨i, (inf_eq_left.mpr (show (f i).val ≤ (f j).val from anti le)).symm⟩
  have small (r : ℝ) (hr : 0 < r) : ∃ V, (ν V).toReal < r ∧ P V := by
    obtain ⟨n, le⟩ := exists_nat_one_div_lt hr
    exact ⟨_, (cost n (f n)).trans le, n+1, rfl⟩
  obtain ⟨U, mo, sum, ok⟩ := summable_exceptions meet small pos
  refine ⟨U, mo, sum, fun n => ⟨(ok n).1, ?_⟩⟩
  obtain ⟨i, eq⟩ := (ok n).2
  exact eq ▸ (f i).property

include faith bool in
theorem SmallParts.label (h : SmallParts ν W ⊤) {ε : ℝ} (pos : 0 < ε) :
    ∃ a : Set ℕ →σ B, Search.mean ν a < ENNReal.ofReal ε ∧
      ∀ i, W i ≠ ⊥ → ∀ n, ¬ W i ≤ partialSup (cells a) n := by
  obtain ⟨U, anti, sum, ok⟩ := h.sequence pos
  obtain ⟨V, cov, c⟩ := cover_complements (μ := ν) faith SigmaFrameHom.id (fun _ => rfl)
    (U := U) (fun i => (ok i).1) (fun i => bool.exists_isCompl _)
  change ∀ i, IsCompl (U i) (V i) at c
  let C := fun i => (⟨V i, U i, (c i).symm⟩ : Clopen B)
  have mono : Monotone fun i => (C i).elt := fun i j le => (c j).Antitone (c i) (anti le)
  let a := Search.firstAnswer C cov
  have by_i (i) : a (Set.Iic i) = V i := Search.firstAnswer_by C cov mono i
  have tail (i) : a (Set.Ioi i) = U i := Search.firstAnswer_tail C cov mono i
  refine ⟨a, ?_, fun i nz n sub => ?_⟩
  · rw [Search.mean_eq_sum_tails]
    simp_rw [tail]
    exact sum
  obtain ⟨D, le, inW, nd, _⟩ := (ok n).2 i nz 1 (by norm_num)
  have incl : partialSup (cells a) n ≤ V n := by
    rw [← by_i]
    apply Finset.sup_le
    intro j hj
    exact a.monotone (Set.singleton_subset_iff.mpr (Nat.le_of_lt (Finset.mem_range.mp hj)))
  exact nd (bot_unique ((le_inf le (inW.trans (sub.trans incl))).trans (c n).inf_eq_bot.le))

variable (b : X →σ B) (closed : Certification.ClosedExhaustion b)

include closed in
theorem split_relative {U : X} {E : B} (hit : b U ⊓ E ≠ ⊥)
    (notAtom : ¬ IsAtom (b U ⊓ E)) :
    ∃ V F, b V ⊓ E ≠ ⊥ ∧ F ≠ ⊥ ∧ Disjoint (b V ⊓ E) F ∧
      (b V ⊓ E) ⊔ F ≤ b U ⊓ E := by
  obtain ⟨A, lt, ne⟩ : ∃ A, A < b U ⊓ E ∧ A ≠ ⊥ := by
    by_contra! bad
    exact notAtom ⟨hit, bad⟩
  obtain ⟨T, F, c, eq⟩ := closed A
  obtain ⟨i, nz⟩ : ∃ i, F i ≠ ⊥ := by
    by_contra! bad
    exact ne (eq.symm.trans (bot_unique (σSup_le _ _ fun i => (bad i).le)))
  have le := (le_σSup F i).trans eq.le
  refine ⟨U ⊓ T i, F i, ?_, nz, ?_, ?_⟩
  · rw [b.map_inf, inf_right_comm]
    exact fun e => lt.not_ge (((c i).disjoint_left_iff.mp (disjoint_iff.mpr e)).trans le)
  · rw [b.map_inf]
    exact (c i).disjoint.mono_left (inf_le_left.trans inf_le_right)
  exact sup_le (inf_le_inf_right E (b.monotone inf_le_left)) (le.trans lt.le)

include closed in
theorem smallParts_of_no_atom (ν : SigmaValuation B) [IsFiniteValuation ν] {E : B}
    (non : ∀ V, ¬ IsAtom (b V ⊓ E)) (U : ℕ → X) :
    SmallParts ν (fun i => b (U i) ⊓ E) ⊤ := by
  intro i ne r hr
  by_contra! bad
  have bound (n : ℕ) (T : X) (le : b T ⊓ E ≤ b (U i) ⊓ E) (nz : b T ⊓ E ≠ ⊥) :
      (n : ℝ) * r ≤ (ν (b T ⊓ E)).toReal := by
    induction n generalizing T with
    | zero => simp
    | succ n ih =>
      obtain ⟨V, F, nv, nf, dis, sub⟩ := split_relative b closed nz (non T)
      have mono := ENNReal.toReal_mono (ν.measure_ne_top _) (ν.mono sub)
      rw [ν.map_sup_of_Disjoint dis, ENNReal.toReal_add (ν.measure_ne_top _)
        (ν.measure_ne_top _)] at mono
      rw [Nat.cast_succ, add_mul, one_mul]
      exact (add_le_add (ih V (le_sup_left.trans (sub.trans le)) nv)
        (bad F le_top (le_sup_right.trans (sub.trans le)) nf)).trans mono
  obtain ⟨n, gt⟩ := exists_nat_gt ((ν (b (U i) ⊓ E)).toReal / r)
  exact (bound n _ le_rfl ne).not_gt ((div_lt_iff₀ hr).mp gt)

include closed faith bool in
theorem unbounded_label (basis : Certification.HasBasis X) {E : B} (ne : E ≠ ⊥)
    (non : ∀ V, ¬ IsAtom (b V ⊓ E)) {ε : ℝ} (pos : 0 < ε) :
    ∃ a : Set ℕ →σ B, Search.mean ν a < ENNReal.ofReal ε ∧
      ¬ LocallyFiniteChoice b (cells a) := by
  obtain ⟨U, detect⟩ := basis
  obtain ⟨a, cheap, miss⟩ := SmallParts.label faith bool
    (smallParts_of_no_atom b closed ν non U) pos
  refine ⟨a, cheap, fun h => ?_⟩
  obtain ⟨V, hit, n, le⟩ := h E ne
  obtain ⟨i, sub, nz⟩ := basis_hit b detect hit
  exact miss i nz n (sub.trans le)

theorem bounded_of_fullPieces (h : FullPieces b) (a : Set ℕ →σ B) :
    LocallyFiniteChoice b (cells a) := by
  intro E ne
  obtain ⟨D, _, nz, all⟩ := h E ne
  obtain ⟨i, hit⟩ := Certification.hits_cover nz (label_cover a)
  obtain ⟨V, eq⟩ := all _ (show D ⊓ a {i} ≤ D from inf_le_left)
  refine ⟨V, by rw [eq]; exact fun e => hit (disjoint_iff.mpr e), i+1, ?_⟩
  rw [eq]
  exact inf_le_right.trans (le_partialSup (cells a) (Nat.lt_succ_self i))

variable {μ : SigmaValuation X} [IsFiniteValuation μ] {fit : IsFitted X}
local notation "H" => Hull μ fit
local notation "J" => embed μ fit

/-- Whether deciding singleton fibres forces observing the whole
integer can be tested under any positive expected-value budget. -/
theorem all_labels_iff (basis : Certification.HasBasis X) {ε : ℝ} (pos : 0 < ε) :
    (∀ a : Set ℕ →σ H, Search.mean (mass μ fit) a < ENNReal.ofReal ε →
      ∃ S : Observer μ fit, separateDecisions J (cells a) = logic S) ↔ FullPieces J := by
  refine ⟨fun all => ?_, fun h a _ =>
    (separate_representable_iff _).mpr (bounded_of_fullPieces J h a)⟩
  rw [fullPieces_iff_atoms J (faithful μ fit) (hull_boolean fit) basis]
  intro E ne
  by_contra! non
  obtain ⟨a, cheap, gap⟩ := unbounded_label (faithful μ fit) (hull_boolean fit) J
    ((hull_covers fit).normal_form (faithful μ fit) (complemented μ fit)) basis ne non pos
  exact gap ((separate_representable_iff a).mp (all a cheap))

end
end LocaleLean.Integration.EventTask
