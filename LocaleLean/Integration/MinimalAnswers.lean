/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.LayeredObservers

/-! # A finite answer menu can give many minimal fitted solutions

In the first k layers the chosen answer must allow every visible
label. In later layers it is unconstrained. Each question is an old
clopen cover. The minimal solutions for the common task correspond
exactly to the inclusion-maximal allowed label sets.
-/

namespace LocaleLean.Integration.Atomic.Layers.Menu
open Filter
noncomputable section
universe u v
variable {α : Type u} {ι : Type v} (A : ι → Set α)

local notation "Old" => reports (⊤ : Filter α)

/-- Answer i permits precisely the labels in A i. -/
def region (i : ι) : Set (Space α) := Set.ofPred fun
  | none => True
  | some (_, a) => a ∈ A i

/-- At stage k only the labels in the first k layers matter. -/
def answer (k : ℕ) (i : ι) : Set (Space α) := tail k ∪ region A i

def supports (k : ℕ) (U : Set (Space α)) : Prop := ∃ i, U ⊆ answer A k i
def good (U : Set (Space α)) : Prop := ∀ k, supports A k U

theorem clopen (k i) : answer A k i ∈ Old ∧ (answer A k i)ᶜ ∈ Old :=
  ⟨fun _ => eventually_atTop.mpr ⟨k, fun _ le => Eventually.of_forall fun _ => .inl le⟩,
    away _ (fun h => h (.inl trivial))⟩

theorem valid (i) : good A (region A i) := fun _ => ⟨i, Set.subset_union_right⟩

theorem good_iff [Finite ι] {U : Set (Space α)} :
    good A U ↔ ∃ i, U ⊆ region A i := by
  classical
  constructor
  · intro h
    by_contra! bad
    have fail (i) : ∃ n a, point n a ∈ U ∧ a ∉ A i := by
      obtain ⟨x, hx, miss⟩ := Set.not_subset.mp (bad i)
      rcases x with _ | ⟨n, a⟩
      · exact (miss trivial).elim
      exact ⟨n, a, hx, miss⟩
    choose n a mem miss using fail
    let _ := Fintype.ofFinite ι
    obtain ⟨i, le⟩ := h (Finset.univ.sup n + 1)
    rcases le (mem i) with late | hit
    · exact (Nat.lt_succ_of_le (Finset.le_sup (f := n) (Finset.mem_univ i))).not_ge late
    exact miss i hit
  rintro ⟨i, le⟩ k
  exact ⟨i, le.trans Set.subset_union_right⟩

/-- Order of the one-bit refinements, with equality detecting duplicate
menu entries. Every label recurs arbitrarily close to the limit. -/
theorem split_iff (i j) :
    splitBy Old (region A i) ⊆ splitBy Old (region A j) ↔ A j ⊆ A i := by
  rw [(base _).split_le_iff (p := none) (by trivial : none ∈ region A i)
    (by trivial : none ∈ region A j), germ_iff (by trivial : none ∈ region A i)]
  constructor
  · intro h
    obtain ⟨n, hn⟩ := h.exists
    exact fun a ha => eventually_top.mp hn a ha
  exact fun sub => Eventually.of_forall fun _ => eventually_top.mpr fun _ h => sub h

variable [Countable α] [Nonempty ι] (cover : ∀ a, ∃ i, a ∈ A i)

include cover in
theorem rows (k) : Covers Old (supports A k) := by
  apply covers_iff.mpr
  rintro (_ | ⟨n, a⟩)
  · obtain ⟨i⟩ := ‹Nonempty ι›
    exact ⟨_, (clopen A k i).1, .inr trivial, i, Set.Subset.rfl⟩
  obtain ⟨i, hi⟩ := cover a
  exact ⟨_, (clopen A k i).1, .inr hi, i, Set.Subset.rfl⟩

omit [Countable α] [Nonempty ι] in
include cover in
theorem isolated (x : Space α) (ne : x ≠ none) : good A {x} := by
  rcases x with _ | ⟨n, a⟩
  · exact (ne rfl).elim
  obtain ⟨i, hi⟩ := cover a
  exact fun k => ⟨i, Set.singleton_subset_iff.mpr (.inr hi)⟩

omit [Nonempty ι] in
include cover in
theorem decision_solves (i) : Solver Old (good A) (splitBy Old (region A i)) :=
  (base _).split_solver (isolated A cover) (by trivial : none ∈ region A i) (valid A i)

variable [Finite ι]

omit [Nonempty ι] in
/-- Any solution must contain the decision of one entire label set. -/
theorem forced_choice {T : Set (Set (Space α))} (s : Solver Old (good A) T) :
    ∃ i, splitBy Old (region A i) ⊆ T := by
  obtain ⟨U, u, ok, le⟩ := (base _).contains_split s
  obtain ⟨i, sub⟩ := (good_iff A).mp ok
  exact ⟨i, ((base _).split_le_iff (by trivial : none ∈ region A i) u).mpr
    ⟨_, (base _).full, trivial, fun _ h => sub h.1⟩ |>.trans le⟩

omit [Nonempty ι] in
include cover in
/-- The complete classification of minimal solutions for a finite menu. -/
theorem minimal_iff {T : Set (Set (Space α))} :
    Minimal (Solver Old (good A)) T ↔
      ∃ i, T = splitBy Old (region A i) ∧ ∀ j, A i ⊆ A j → A j ⊆ A i := by
  constructor
  · intro h
    obtain ⟨i, sub⟩ := forced_choice A h.1
    have eq := Set.Subset.antisymm (h.2 (decision_solves A cover i) sub) sub
    subst T
    exact ⟨i, rfl, fun j le => (split_iff A i j).mp
      (h.2 (decision_solves A cover j) ((split_iff A j i).mpr le))⟩
  rintro ⟨i, rfl, maximal⟩
  refine ⟨decision_solves A cover i, fun {T} t le => ?_⟩
  obtain ⟨j, sub⟩ := forced_choice A t
  exact ((split_iff A i j).mpr (maximal j ((split_iff A j i).mp (sub.trans le)))).trans sub

omit [Nonempty ι] in
include cover in
theorem least_iff :
    (∃ T, IsLeast {T | Solver Old (good A) T} T) ↔ ∃ i, A i = Set.univ := by
  constructor
  · rintro ⟨T, t, smallest⟩
    obtain ⟨i, sub⟩ := forced_choice A t
    refine ⟨i, Set.eq_univ_iff_forall.mpr fun a => ?_⟩
    obtain ⟨j, mem⟩ := cover a
    exact (split_iff A i j).mp (sub.trans (smallest (a := _) (decision_solves A cover j))) mem
  rintro ⟨i, eq⟩
  refine ⟨_, decision_solves A cover i, ?_⟩
  intro T t
  obtain ⟨j, sub⟩ := forced_choice A t
  exact ((split_iff A i j).mpr (eq ▸ Set.subset_univ _)).trans sub
/-- With singleton label sets, different answers give incomparable
minimal solutions. Taking α = Bool gives precisely two. -/
theorem singleton_menu {β : Type*} [Finite β] (x y : β) (ne : x ≠ y) :
    let S := reports (⊤ : Filter β)
    let B := fun z : β => ({z} : Set β)
    let T := fun z => splitBy S (region B z)
    (∀ k, Covers S (supports B k)) ∧
    (∀ R, Minimal (Solver S (good B)) R ↔ ∃ z, R = T z) ∧
    ¬ T x ⊆ T y ∧ ¬ T y ⊆ T x ∧ ¬ ∃ R, IsLeast {R | Solver S (good B) R} R := by
  intro S B T
  let _ : Nonempty β := ⟨x⟩
  have c (z : β) : ∃ b, z ∈ B b := ⟨z, rfl⟩
  have cmp (a b) : T a ⊆ T b ↔ b = a := by
    rw [show T a ⊆ T b ↔ B b ⊆ B a from split_iff B a b]
    exact Set.singleton_subset_iff
  refine ⟨rows B c, fun R => ?_, mt (cmp _ _).mp ne.symm, mt (cmp _ _).mp ne, ?_⟩
  · rw [minimal_iff B c]
    constructor
    · rintro ⟨z, eq, _⟩
      exact ⟨z, eq⟩
    rintro ⟨z, eq⟩
    refine ⟨z, eq, fun w sub => ?_⟩
    have h : z = w := sub rfl
    exact h ▸ Set.Subset.rfl
  intro h
  obtain ⟨z, eq⟩ := (least_iff B c).mp h
  have a : x = z := show x ∈ B z by rw [eq]; trivial
  have b : y = z := show y ∈ B z by rw [eq]; trivial
  exact ne (a.trans b.symm)

end
end LocaleLean.Integration.Atomic.Layers.Menu
