/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.Simple

/-!
# Disjoint partition normalization

A partition representation has pairwise disjoint, nonempty clopen domains
covering `⊤`. Each domain carries one rational coefficient; zero coefficients
are retained so that the zero region remains covered.

Normalization starts with the zero function on `⊤`. Adjoining `q χ_S` splits
each existing cell `T` into `T ⊓ S` and `T ⊓ Sᶜ`, adding `q` to its coefficient
on the first part. Empty cells are removed at the end. This is a finite
Boolean refinement, not a canonical ordering or grouping by coefficient.
-/

universe u

namespace LocaleLean.Integration

open Reals

variable {X : Type u} [SigmaFrame X]

namespace SimpleRep

/-- The union of the domains in a finite expression. -/
def cover : SimpleRep X → Clopen X
  | [] => ⊥
  | (_, S) :: s => S ⊔ cover s

/-- The domains are pairwise disjoint and cover the whole locale.
Empty cells are permitted at this intermediate stage. -/
def IsDisjointCover (s : SimpleRep X) : Prop :=
  s.Pairwise (fun a b => Disjoint a.2 b.2) ∧ cover s = ⊤

/-- A partition representation additionally has no empty cells. -/
def IsPartition (s : SimpleRep X) : Prop :=
  IsDisjointCover s ∧ ∀ t ∈ s, t.2 ≠ ⊥

/-- Add an indicator term to an expression by splitting all its domains. -/
def addTerm (q : ℚ) (S : Clopen X) (s : SimpleRep X) : SimpleRep X :=
  s.flatMap fun t => [(q + t.1, t.2 ⊓ S), (t.1, t.2 ⊓ Sᶜ)]

@[simp] theorem cover_addTerm (q : ℚ) (S : Clopen X) (s : SimpleRep X) :
    cover (addTerm q S s) = cover s := by
  induction s with
  | nil => rfl
  | cons t s ih =>
    rcases t with ⟨r, T⟩
    change (T ⊓ S) ⊔ ((T ⊓ Sᶜ) ⊔ cover (addTerm q S s)) = T ⊔ cover s
    rw [ih, ← sup_assoc, ← inf_sup_left, sup_compl_eq_top, inf_top_eq]

/-- Each output cell lies within its input cell. -/
private theorem addTerm_cell_le (q : ℚ) (S : Clopen X) (t a : ℚ × Clopen X)
    (ha : a ∈ [(q + t.1, t.2 ⊓ S), (t.1, t.2 ⊓ Sᶜ)]) : a.2 ≤ t.2 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl <;> exact inf_le_left

theorem pairwise_addTerm (q : ℚ) (S : Clopen X) {s : SimpleRep X}
    (hs : s.Pairwise (fun a b => Disjoint a.2 b.2)) :
    (addTerm q S s).Pairwise (fun a b => Disjoint a.2 b.2) := by
  apply List.pairwise_flatMap.mpr
  refine ⟨?_, hs.imp ?_⟩
  · intro t _
    apply List.pairwise_pair.mpr
    exact disjoint_compl_right.mono inf_le_right inf_le_right
  · intro t u htu a ha b hb
    exact htu.mono (addTerm_cell_le q S t a ha) (addTerm_cell_le q S u b hb)

theorem IsDisjointCover.addTerm {s : SimpleRep X} (hs : IsDisjointCover s)
    (q : ℚ) (S : Clopen X) : IsDisjointCover (addTerm q S s) :=
  ⟨pairwise_addTerm q S hs.1, (cover_addTerm q S s).trans hs.2⟩

/-- Unweighted sum of the indicators of all cells. -/
noncomputable def indicatorSum (s : SimpleRep X) : C X :=
  (s.map fun t => t.2.χ).sum

private theorem disjoint_cover (S : Clopen X) {s : SimpleRep X}
    (h : ∀ t ∈ s, Disjoint S t.2) : Disjoint S (cover s) := by
  induction s with
  | nil => exact disjoint_bot_right
  | cons t s ih =>
    exact (h t (List.mem_cons_self)).sup_right
      (ih fun a ha => h a (List.mem_cons_of_mem _ ha))

/-- For disjoint cells, their indicator sum is the indicator of their union. -/
theorem indicatorSum_eq_char_cover {s : SimpleRep X}
    (hs : s.Pairwise (fun a b => Disjoint a.2 b.2)) :
    indicatorSum s = (cover s).χ := by
  induction s with
  | nil => simp [indicatorSum, cover]
  | cons t s ih =>
    obtain ⟨ht, hs⟩ := List.pairwise_cons.mp hs
    change t.2.χ + indicatorSum s = (t.2 ⊔ cover s).χ
    rw [ih hs]
    symm
    apply Clopen.χ_sup_of_disjoint
    change (t.2 ⊓ cover s).elt = (⊥ : Clopen X).elt
    rw [(disjoint_cover t.2 ht).eq_bot]

theorem IsDisjointCover.indicatorSum_eq_one {s : SimpleRep X}
    (hs : IsDisjointCover s) : indicatorSum s = 1 := by
  rw [indicatorSum_eq_char_cover hs.1, hs.2, Clopen.χ_top]

/-- The evaluation formula before imposing the covering condition. -/
theorem eval_addTerm (q : ℚ) (S : Clopen X) (s : SimpleRep X) :
    eval (addTerm q S s) = (q : ℝ) • (S.χ * indicatorSum s) + eval s := by
  induction s with
  | nil => simp [addTerm, indicatorSum]
  | cons t s ih =>
    rcases t with ⟨r, T⟩
    change ((q + r : ℚ) : ℝ) • (T ⊓ S).χ +
      ((r : ℝ) • (T ⊓ Sᶜ).χ + eval (addTerm q S s)) =
      (q : ℝ) • (S.χ * (T.χ + indicatorSum s)) + ((r : ℝ) • T.χ + eval s)
    rw [ih, Rat.cast_add, add_smul]
    have hsplit : (r : ℝ) • (T ⊓ S).χ + (r : ℝ) • (T ⊓ Sᶜ).χ =
        (r : ℝ) • T.χ := by rw [← smul_add, ← Clopen.χ_split]
    have hχ : (T ⊓ S).χ = S.χ * T.χ := by
      rw [inf_comm]
      exact Clopen.χ_inf S T
    rw [mul_add, smul_add]
    calc
      _ = (q : ℝ) • (T ⊓ S).χ +
          ((r : ℝ) • (T ⊓ S).χ + (r : ℝ) • (T ⊓ Sᶜ).χ) +
          ((q : ℝ) • (S.χ * indicatorSum s) + eval s) := by abel
      _ = _ := by rw [hsplit, hχ]; abel

/-- On a partition, adjoining a term has exactly the intended meaning. -/
theorem eval_addTerm_of_isDisjointCover {s : SimpleRep X} (hs : IsDisjointCover s)
    (q : ℚ) (S : Clopen X) :
    eval (addTerm q S s) = (q : ℝ) • S.χ + eval s := by
  rw [SimpleRep.eval_addTerm, hs.indicatorSum_eq_one, mul_one]

/-- Normalize by successive bisection, temporarily retaining empty cells. -/
def normalizeRaw : SimpleRep X → SimpleRep X
  | [] => [(0, ⊤)]
  | (q, S) :: s => addTerm q S (normalizeRaw s)

theorem normalizeRaw_isDisjointCover (s : SimpleRep X) :
    IsDisjointCover (normalizeRaw s) := by
  induction s with
  | nil => exact ⟨List.pairwise_singleton _ _, sup_bot_eq _⟩
  | cons t s ih => exact ih.addTerm t.1 t.2

@[simp] theorem eval_normalizeRaw (s : SimpleRep X) : eval (normalizeRaw s) = eval s := by
  induction s with
  | nil => simp [normalizeRaw]
  | cons t s ih =>
    change eval (addTerm t.1 t.2 (normalizeRaw s)) = (t.1 : ℝ) • t.2.χ + eval s
    rw [eval_addTerm_of_isDisjointCover (normalizeRaw_isDisjointCover s), ih]

/-- Discard empty cells, but retain zero coefficients on nonempty cells. -/
noncomputable def removeEmpty (s : SimpleRep X) : SimpleRep X :=
  s.filter (fun t => by classical exact decide (t.2 ≠ ⊥))

@[simp] theorem mem_removeEmpty (t : ℚ × Clopen X) (s : SimpleRep X) :
    t ∈ removeEmpty s ↔ t ∈ s ∧ t.2 ≠ ⊥ := by
  classical
  simp [removeEmpty]

@[simp] theorem cover_removeEmpty (s : SimpleRep X) : cover (removeEmpty s) = cover s := by
  classical
  induction s with
  | nil => rfl
  | cons t s ih =>
    rcases t with ⟨q, S⟩
    by_cases hS : S = ⊥
    · subst S
      simpa [removeEmpty, cover] using ih
    · simpa [removeEmpty, cover, hS] using congrArg (S ⊔ ·) ih

@[simp] theorem eval_removeEmpty (s : SimpleRep X) : eval (removeEmpty s) = eval s := by
  classical
  induction s with
  | nil => rfl
  | cons t s ih =>
    rcases t with ⟨q, S⟩
    by_cases hS : S = ⊥
    · subst S
      simpa [removeEmpty] using ih
    · simpa [removeEmpty, hS] using congrArg ((q : ℝ) • S.χ + ·) ih

theorem IsDisjointCover.removeEmpty {s : SimpleRep X} (hs : IsDisjointCover s) :
    IsPartition (removeEmpty s) := by
  classical
  refine ⟨⟨hs.1.filter _, (cover_removeEmpty s).trans hs.2⟩, ?_⟩
  intro t ht
  exact (mem_removeEmpty t s).mp ht |>.2

/-- No nonempty domain occurs twice in a partition representation. -/
theorem IsPartition.nodup_domains {s : SimpleRep X} (hs : IsPartition s) :
    (s.map Prod.snd).Nodup := by
  apply List.pairwise_map.mpr
  apply hs.1.1.imp_of_mem
  intro a b ha _ hab heq
  apply hs.2 a ha
  rw [← heq] at hab
  exact disjoint_self.mp hab

/-- A finite disjoint partition representation of a raw simple expression. -/
noncomputable def normalize (s : SimpleRep X) : SimpleRep X :=
  removeEmpty (normalizeRaw s)

theorem normalize_isPartition (s : SimpleRep X) : IsPartition (normalize s) :=
  (normalizeRaw_isDisjointCover s).removeEmpty

@[simp] theorem eval_normalize (s : SimpleRep X) : eval (normalize s) = eval s := by
  rw [normalize, eval_removeEmpty, eval_normalizeRaw]

end SimpleRep

/-- Every simple function has a disjoint clopen partition representation. -/
theorem IsSimple.exists_partition {f : C X} (hf : IsSimple f) :
    ∃ s : SimpleRep X, s.IsPartition ∧ s.eval = f := by
  obtain ⟨s, rfl⟩ := hf
  exact ⟨s.normalize, s.normalize_isPartition, s.eval_normalize⟩

/-- Partition representations characterize exactly the same simple functions. -/
theorem isSimple_iff_exists_partition (f : C X) :
    IsSimple f ↔ ∃ s : SimpleRep X, s.IsPartition ∧ s.eval = f :=
  ⟨IsSimple.exists_partition, fun ⟨s, _, hs⟩ => ⟨s, hs⟩⟩

end LocaleLean.Integration
