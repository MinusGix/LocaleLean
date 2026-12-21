/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/

import LocaleLean.Integration.ExactAnswers

/-! # A cheaper sufficient integer with exactly the same removals

Coarsening a countable observation by taking finite blocks of labels
can give arbitrarily small mean. The events on which its values are
bounded stay exactly the same. Thus we preserve every sufficiency
condition closed under finite unions and *all* removed sublocales.
-/

open scoped ENNReal
namespace LocaleLean.Integration.EventTask
open SigmaCompleteLattice SigmaValuation Conditioning TailLaw ReportFamily Search
open SigmaSublocale (IsFitted IsGDelta)
noncomputable section
universe u
variable {X B : Type u} [SigmaFrame X] [SigmaFrame B] {ν : SigmaValuation B}
  [IsFiniteValuation ν] {Z : SigmaSublocale X}

theorem finiteUnion_le_iff {P : LowerSet B} {f : ℕ → B}
    (add : ∀ A ∈ P, ∀ D ∈ P, D ⊔ A ∈ P) :
    finiteUnion f ≤ P ↔ ∀ i, f i ∈ P := by
  refine ⟨fun le i => le (member_le_union f (show f i ∈ oneMember f from ⟨i, le_rfl⟩)), ?_⟩
  intro h
  have a (i) : partialSup f i ∈ P := by
    induction i with
    | zero => rw [partialSup_zero]; exact P.lower bot_le (h 0)
    | succ i ih => rw [partialSup_succ]; exact add _ ih _ (h i)
  rintro D ⟨i, le⟩
  exact P.lower le (a i)

theorem finiteUnion_join (f : ℕ → B) :
    ∀ A ∈ finiteUnion f, ∀ D ∈ finiteUnion f, D ⊔ A ∈ finiteUnion f := by
  rintro A ⟨i, a⟩ D ⟨k, d⟩
  exact ⟨max k i, sup_le (d.trans (partialSup_mono f (le_max_left _ _)))
    (a.trans (partialSup_mono f (le_max_right _ _)))⟩

theorem compress (b : X →σ B) (faith : Random.IsFaithful ν)
    (a : Set ℕ →σ B) {ε : ℝ} (pos : 0 < ε) :
    ∃ c : Set ℕ →σ B, mean ν c < ENNReal.ofReal ε ∧ labelReports b c ⊆ labelReports b a ∧
      finiteUnion (cells c) = finiteUnion (cells a) := by
  let W n := labelBit a {n}
  have eq (n) : (seen W n).elt = partialSup (cells a) n := seen_eq W n
  have large (r : ℝ) (p : 0 < r) :
      ∃ D ∈ Set.range (seen W), (ν D.compl).toReal < r := by
    obtain ⟨n, small⟩ := small_remainder ν (cells a) p
    exact ⟨_, Set.mem_range_self n, small (seen W n).compl
      (by rw [← eq]; exact (seen W n).isCompl'.disjoint)
      (by rw [show σSup (cells a) = ⊤ from label_cover a]; exact le_top)⟩
  obtain ⟨C, cov, blk, cost⟩ := fast_search faith large pos
  choose f e using blk
  have s := (label_decisions b a).1
  have ok (i) : Known (labelReports b a) (C i) :=
    (e i) ▸ known_seen s (C := W) (fun j => known_label b a {j}) (f i)
  let c := firstAnswer C cov
  refine ⟨c, cost, label_le b c s (fun n => ?_), le_antisymm ?_ ?_⟩
  · rw [show c = firstAnswer C cov from rfl, firstAnswer_eq]
    exact known_first s ok n
  · apply (finiteUnion_le_iff (finiteUnion_join _)).mpr
    intro i
    refine ⟨f i, ?_⟩
    rw [cells, show c = firstAnswer C cov from rfl, firstAnswer_eq, ← eq, e]
    exact inf_le_left
  apply (finiteUnion_le_iff (finiteUnion_join _)).mpr
  intro i
  by_cases ex : ∃ j, i < f j
  · obtain ⟨j, h⟩ := ex
    refine ⟨j+1, ?_⟩
    rw [show c = firstAnswer C cov from rfl, first_prefix]
    exact (le_partialSup (cells a) h).trans ((eq (f j)).ge.trans
      (by rw [e]; exact le_partialSup (fun i => (C i).elt) (Nat.lt_succ_self j)))
  push Not at ex
  have all : ⊤ ≤ partialSup (cells a) i := by
    rw [← cov]
    apply σSup_le
    intro j
    rw [← e j, eq]
    exact partialSup_mono _ (ex j)
  have off : Disjoint (a {i}) (a (Set.Iio i)) := by
    apply disjoint_iff.mpr
    rw [← a.map_inf, show ({i} : Set ℕ) ⊓ Set.Iio i = ⊥ by ext; simp, a.map_bot]
  rw [cell_prefix] at all
  exact ⟨0, (le_inf le_rfl (le_top.trans all) |>.trans off.le_bot).trans bot_le⟩

variable {μ : SigmaValuation X} [IsFiniteValuation μ] {fit : IsFitted X}
    {P : LowerSet (Hull μ fit)} {S : Set (Hull μ fit)}
local notation "H" => Hull μ fit
local notation "J" => embed μ fit
local notation "M" => mass μ fit

theorem removes_label (a : Set ℕ →σ H) :
    Removes J Z (labelReports J a) ↔ finiteUnion (cells a) ≤ avoids J Z := by
  have add : ∀ A ∈ avoids J Z, ∀ D ∈ avoids J Z, D ⊔ A ∈ avoids J Z := by
    intro A h D k
    change Disjoint (carrier J (D ⊔ A)) Z
    rw [carrier.sup]
    exact Disjoint.sup_left k h
  rw [finiteUnion_le_iff add]
  exact ⟨fun h i => h.charts_le (faithful μ fit) (hull_boolean fit) fit (label_charts J a i),
    fun h => removes_of_solves (faithful μ fit) (hull_boolean fit) fit (label_decisions J a).1
      ⟨cells a, label_cover a, fun i => ⟨label_mem _ _ _, h i⟩⟩⟩

theorem cheap_same_removals (h : ByLabel J (P : Set H) S)
    (add : ∀ A ∈ P, ∀ D ∈ P, D ⊔ A ∈ P) {ε : ℝ} (pos : 0 < ε) :
    ∃ a : Set ℕ →σ H, mean M a < ENNReal.ofReal ε ∧ Sufficient P a ∧
      labelReports J a ⊆ S ∧ ∀ Y, Removes J Y (labelReports J a) ↔ Removes J Y S := by
  obtain ⟨a, rfl, ok⟩ := h
  obtain ⟨c, cost, le, eq⟩ := compress J (faithful μ fit) a pos
  refine ⟨c, cost, (finiteUnion_le_iff add).mp (eq.le.trans
    ((finiteUnion_le_iff add).mpr ok)), le, fun Y => ?_⟩
  rw [removes_label, removes_label, eq]

theorem ClosedAnswers.cheap_exact_iff (h : ClosedAnswers J P) (p : ⊥ ∈ P)
    (add : ∀ A ∈ P, ∀ D ∈ P, D ⊔ A ∈ P) {ε : ℝ} (pos : 0 < ε) :
    (∃ a : Set ℕ →σ H, mean M a < ENNReal.ofReal ε ∧ Sufficient P a ∧
      RemovesExactly J Z (labelReports J a)) ↔
    ∃ S, Refinement μ fit S ∧ Solves (P : Set H) S ∧ RemovesExactly J Z S := by
  rw [← h.exact_label_iff p]
  constructor
  · rintro ⟨a, _, ok, r⟩
    exact ⟨_, ⟨a, rfl, ok⟩, r⟩
  rintro ⟨_, lab, r⟩
  obtain ⟨a, cost, ok, _, same⟩ := cheap_same_removals lab add pos
  exact ⟨a, cost, ok, fun Y => (same Y).trans (r Y)⟩

theorem ClosedAnswers.forced_cheap (h : ClosedAnswers J P)
    (possible : Solves (P : Set H) Set.univ)
    (add : ∀ A ∈ P, ∀ D ∈ P, D ⊔ A ∈ P) {ε : ℝ} (pos : 0 < ε) :
    (∀ a : Set ℕ →σ H, mean M a < ENNReal.ofReal ε → Sufficient P a →
      Removes J Z (labelReports J a)) ↔ Z ⊓ Random.ran μ ≤ obstruction J P ⊤ := by
  rw [← h.forced_labels possible]
  constructor
  · intro all S lab
    obtain ⟨a, cost, ok, le, _⟩ := cheap_same_removals lab add pos
    exact (all a cost ok).mono le
  exact fun all a _ ok => all _ ⟨a, rfl, ok⟩

end
end LocaleLean.Integration.EventTask
