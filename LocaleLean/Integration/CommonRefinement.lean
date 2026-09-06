/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.Partition
import Mathlib.Algebra.Module.Torsion.Field

/-!
# Common refinements and coefficient comparison

Intersecting the cells of two partitions gives a shared partition. Keeping
one or the other input coefficient on each intersection represents the two
original functions. Equal functions have equal coefficients on every nonempty
intersection; the proof isolates a cell by multiplication with its indicator.
No points or spatiality assumption on the target locale are needed.
-/

universe u

namespace LocaleLean.Integration

open Reals

variable {X : Type u} [SigmaFrame X]

namespace Clopen

theorem χ_mul_of_disjoint {S T : Clopen X} (h : Disjoint S T) : S.χ * T.χ = 0 := by
  change C.mul S.χ T.χ = 0
  rw [← χ_inf, h.eq_bot, χ_bot]

theorem χ_mul_of_le {S T : Clopen X} (h : T ≤ S) : S.χ * T.χ = T.χ := by
  change C.mul S.χ T.χ = T.χ
  rw [← χ_inf, inf_eq_right.mpr h]

/-- An indicator of a nonempty clopen is a nonzero vector in `C X`. -/
theorem χ_ne_zero {S : Clopen X} (hS : S ≠ ⊥) : S.χ ≠ 0 := by
  intro h
  have hz : (0 : C X) (gen 0 2) = ⊥ :=
    C.ofReal_gen_of_not_mem 0 0 2 (by norm_num)
  have hv := congrArg (fun f : C X => f (gen 0 2)) h
  rw [hz, χ_gen, charFun_apply] at hv
  have he : S.elt = ⊥ := by simpa [partialChar] using hv
  exact hS (Clopen.ext he)

/-- A nonempty clopen detects its rational coefficient. -/
theorem rat_smul_χ_injective {S : Clopen X} (hS : S ≠ ⊥) :
    Function.Injective (fun q : ℚ => (q : ℝ) • S.χ) := by
  intro q r h
  exact_mod_cast smul_left_injective ℝ (χ_ne_zero hS) h

end Clopen

namespace SimpleRep

/-- Intersect every pair of cells and choose their new coefficient with `c`. -/
def refineWith (c : ℚ → ℚ → ℚ) (s t : SimpleRep X) : SimpleRep X :=
  s.flatMap fun a => t.map fun b => (c a.1 b.1, a.2 ⊓ b.2)

private theorem cover_map_inter (c : ℚ → ℚ → ℚ) (a : ℚ × Clopen X)
    (t : SimpleRep X) :
    cover (t.map fun b => (c a.1 b.1, a.2 ⊓ b.2)) = a.2 ⊓ cover t := by
  induction t with
  | nil => simp [cover]
  | cons b t ih =>
    change (a.2 ⊓ b.2) ⊔ cover (t.map _) = a.2 ⊓ (b.2 ⊔ cover t)
    rw [ih, inf_sup_left]

private theorem cover_append (s t : SimpleRep X) : cover (s ++ t) = cover s ⊔ cover t := by
  induction s with
  | nil => simp [cover]
  | cons a s ih => simpa only [List.cons_append, cover, sup_assoc] using congrArg (a.2 ⊔ ·) ih

theorem cover_refineWith (c : ℚ → ℚ → ℚ) (s t : SimpleRep X) :
    cover (refineWith c s t) = cover s ⊓ cover t := by
  induction s with
  | nil => simp [refineWith, cover]
  | cons a s ih =>
    change cover (t.map (fun b => (c a.1 b.1, a.2 ⊓ b.2)) ++ refineWith c s t) = _
    rw [cover_append, cover_map_inter, ih]
    exact (inf_sup_right a.2 (cover s) (cover t)).symm

theorem pairwise_refineWith (c : ℚ → ℚ → ℚ) {s t : SimpleRep X}
    (hs : s.Pairwise (fun a b => Disjoint a.2 b.2))
    (ht : t.Pairwise (fun a b => Disjoint a.2 b.2)) :
    (refineWith c s t).Pairwise (fun a b => Disjoint a.2 b.2) := by
  apply List.pairwise_flatMap.mpr
  refine ⟨?_, hs.imp ?_⟩
  · intro a _
    apply List.pairwise_map.mpr
    exact ht.imp fun h => h.mono inf_le_right inf_le_right
  · intro a b hab x hx y hy
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hy
    exact hab.mono inf_le_left inf_le_left

theorem isDisjointCover_refineWith (c : ℚ → ℚ → ℚ) {s t : SimpleRep X}
    (hs : IsDisjointCover s) (ht : IsDisjointCover t) :
    IsDisjointCover (refineWith c s t) := by
  refine ⟨pairwise_refineWith c hs.1 ht.1, ?_⟩
  rw [cover_refineWith, hs.2, ht.2, inf_idem]

private theorem eval_row_left (a : ℚ × Clopen X) (t : SimpleRep X) :
    eval (t.map fun b => (a.1, a.2 ⊓ b.2)) =
      (a.1 : ℝ) • (a.2.χ * indicatorSum t) := by
  induction t with
  | nil => simp [indicatorSum]
  | cons b t ih =>
    change (a.1 : ℝ) • (a.2 ⊓ b.2).χ + eval (t.map _) =
      (a.1 : ℝ) • (a.2.χ * (b.2.χ + indicatorSum t))
    rw [ih]
    have hχ : (a.2 ⊓ b.2).χ = a.2.χ * b.2.χ := Clopen.χ_inf _ _
    rw [hχ, mul_add, smul_add]

theorem eval_refineWith_left (s t : SimpleRep X) :
    eval (refineWith (fun q _ => q) s t) = eval s * indicatorSum t := by
  induction s with
  | nil => simp [refineWith]
  | cons a s ih =>
    change eval (t.map (fun b => (a.1, a.2 ⊓ b.2)) ++
      refineWith (fun q _ => q) s t) = _
    rw [eval_append, eval_row_left, ih, eval_cons, add_mul, smul_mul_assoc]

theorem eval_refineWith_right (s t : SimpleRep X) :
    eval (refineWith (fun _ r => r) s t) = indicatorSum s * eval t := by
  induction s with
  | nil => simp [refineWith, indicatorSum]
  | cons a s ih =>
    change eval (inter a.2 t ++ refineWith (fun _ r => r) s t) =
      (a.2.χ + indicatorSum s) * eval t
    rw [eval_append, eval_inter, ih, add_mul]

/-- Shared intersection partition carrying the first function's coefficients. -/
noncomputable def commonLeft (s t : SimpleRep X) : SimpleRep X :=
  removeEmpty (refineWith (fun q _ => q) s t)

/-- The same cells, in the same order, carrying the second function's coefficients. -/
noncomputable def commonRight (s t : SimpleRep X) : SimpleRep X :=
  removeEmpty (refineWith (fun _ r => r) s t)

theorem commonLeft_isPartition {s t : SimpleRep X}
    (hs : IsDisjointCover s) (ht : IsDisjointCover t) : IsPartition (commonLeft s t) :=
  (isDisjointCover_refineWith _ hs ht).removeEmpty

theorem commonRight_isPartition {s t : SimpleRep X}
    (hs : IsDisjointCover s) (ht : IsDisjointCover t) : IsPartition (commonRight s t) :=
  (isDisjointCover_refineWith _ hs ht).removeEmpty

theorem eval_commonLeft (s : SimpleRep X) {t : SimpleRep X} (ht : IsDisjointCover t) :
    eval (commonLeft s t) = eval s := by
  rw [commonLeft, eval_removeEmpty, eval_refineWith_left, ht.indicatorSum_eq_one, mul_one]

theorem eval_commonRight {s : SimpleRep X} (hs : IsDisjointCover s) (t : SimpleRep X) :
    eval (commonRight s t) = eval t := by
  rw [commonRight, eval_removeEmpty, eval_refineWith_right, hs.indicatorSum_eq_one, one_mul]

private theorem domains_removeEmpty (s : SimpleRep X) :
    (removeEmpty s).map Prod.snd =
      (s.map Prod.snd).filter (fun S => by classical exact decide (S ≠ ⊥)) := by
  classical
  induction s with
  | nil => rfl
  | cons a s ih =>
    by_cases ha : a.2 = ⊥
    · simpa [removeEmpty, ha] using ih
    · simpa [removeEmpty, ha] using congrArg (a.2 :: ·) ih

/-- The common representations have exactly the same nonempty domains. -/
theorem common_domains (s t : SimpleRep X) :
    (commonLeft s t).map Prod.snd = (commonRight s t).map Prod.snd := by
  rw [commonLeft, commonRight, domains_removeEmpty, domains_removeEmpty]
  congr 1
  simp [refineWith, List.map_flatMap, List.map_map, Function.comp_def]

/-- Multiplication by an indicator kills all terms on disjoint cells. -/
theorem eval_mul_char_eq_zero (s : SimpleRep X) (U : Clopen X)
    (h : ∀ a ∈ s, Disjoint a.2 U) : eval s * U.χ = 0 := by
  induction s with
  | nil => simp
  | cons a s ih =>
    rw [eval_cons, add_mul, smul_mul_assoc, Clopen.χ_mul_of_disjoint (h a List.mem_cons_self),
      smul_zero, zero_add]
    exact ih fun b hb => h b (List.mem_cons_of_mem _ hb)

/-- On a subcell of one partition cell, evaluation is its coefficient times the indicator. -/
theorem eval_mul_char_of_mem {s : SimpleRep X}
    (hs : s.Pairwise (fun a b => Disjoint a.2 b.2)) {a : ℚ × Clopen X} (ha : a ∈ s)
    {U : Clopen X} (hU : U ≤ a.2) : eval s * U.χ = (a.1 : ℝ) • U.χ := by
  induction s with
  | nil => simp at ha
  | cons b s ih =>
    obtain ⟨hb, hs⟩ := List.pairwise_cons.mp hs
    rcases List.mem_cons.mp ha with rfl | ha
    · rw [eval_cons, add_mul, smul_mul_assoc, Clopen.χ_mul_of_le hU]
      rw [eval_mul_char_eq_zero s U (fun c hc => (hb c hc).symm.mono le_rfl hU), add_zero]
    · rw [eval_cons, add_mul, smul_mul_assoc,
        Clopen.χ_mul_of_disjoint ((hb a ha).mono le_rfl hU), smul_zero, zero_add]
      exact ih hs ha

/-- Equal represented functions agree in coefficient on every nonempty overlap. -/
theorem coeff_eq_on_overlap {s t : SimpleRep X}
    (hs : s.Pairwise (fun a b => Disjoint a.2 b.2))
    (ht : t.Pairwise (fun a b => Disjoint a.2 b.2)) (he : eval s = eval t)
    {a b : ℚ × Clopen X} (ha : a ∈ s) (hb : b ∈ t) (hne : a.2 ⊓ b.2 ≠ ⊥) :
    a.1 = b.1 := by
  apply Clopen.rat_smul_χ_injective hne
  calc
    (a.1 : ℝ) • (a.2 ⊓ b.2).χ = eval s * (a.2 ⊓ b.2).χ :=
      (eval_mul_char_of_mem hs ha inf_le_left).symm
    _ = eval t * (a.2 ⊓ b.2).χ := by rw [he]
    _ = (b.1 : ℝ) • (a.2 ⊓ b.2).χ := eval_mul_char_of_mem ht hb inf_le_right

private theorem eval_row_eq (c d : ℚ → ℚ → ℚ) (a : ℚ × Clopen X) (t : SimpleRep X)
    (h : ∀ b ∈ t, a.2 ⊓ b.2 ≠ ⊥ → c a.1 b.1 = d a.1 b.1) :
    eval (t.map fun b => (c a.1 b.1, a.2 ⊓ b.2)) =
      eval (t.map fun b => (d a.1 b.1, a.2 ⊓ b.2)) := by
  induction t with
  | nil => rfl
  | cons b t ih =>
    change (c a.1 b.1 : ℝ) • (a.2 ⊓ b.2).χ + eval (t.map _) =
      (d a.1 b.1 : ℝ) • (a.2 ⊓ b.2).χ + eval (t.map _)
    rw [ih (fun u hu => h u (List.mem_cons_of_mem _ hu))]
    by_cases he : a.2 ⊓ b.2 = ⊥
    · rw [he, Clopen.χ_bot, smul_zero, smul_zero]
    · rw [h b List.mem_cons_self he]

/-- Coefficients on empty intersections do not affect evaluation. -/
theorem eval_refineWith_eq_of_agree (c d : ℚ → ℚ → ℚ) (s t : SimpleRep X)
    (h : ∀ a ∈ s, ∀ b ∈ t, a.2 ⊓ b.2 ≠ ⊥ → c a.1 b.1 = d a.1 b.1) :
    eval (refineWith c s t) = eval (refineWith d s t) := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    change eval (t.map (fun b => (c a.1 b.1, a.2 ⊓ b.2)) ++ refineWith c s t) =
      eval (t.map (fun b => (d a.1 b.1, a.2 ⊓ b.2)) ++ refineWith d s t)
    rw [eval_append, eval_append,
      eval_row_eq c d a t (h a List.mem_cons_self),
      ih (fun b hb => h b (List.mem_cons_of_mem _ hb))]

/-- Equality of partition functions is exactly coefficient agreement on nonempty overlaps. -/
theorem eval_eq_iff_coeff_eq_on_overlaps {s t : SimpleRep X}
    (hs : IsDisjointCover s) (ht : IsDisjointCover t) :
    eval s = eval t ↔ ∀ a ∈ s, ∀ b ∈ t, a.2 ⊓ b.2 ≠ ⊥ → a.1 = b.1 := by
  refine ⟨fun he a ha b hb hne => coeff_eq_on_overlap hs.1 ht.1 he ha hb hne, ?_⟩
  intro h
  have he := eval_refineWith_eq_of_agree (fun q _ => q) (fun _ r => r) s t h
  rw [eval_refineWith_left, eval_refineWith_right, ht.indicatorSum_eq_one,
    hs.indicatorSum_eq_one, mul_one, one_mul] at he
  exact he

/-- On a fixed ordered list of nonempty disjoint domains, coefficients are unique. -/
theorem eq_of_eval_eq_of_domains_eq {s t : SimpleRep X}
    (hs : s.Pairwise (fun a b => Disjoint a.2 b.2))
    (hne : ∀ a ∈ s, a.2 ≠ ⊥)
    (ht : t.Pairwise (fun a b => Disjoint a.2 b.2))
    (hd : s.map Prod.snd = t.map Prod.snd) (he : eval s = eval t) : s = t := by
  induction s generalizing t with
  | nil => simpa using hd.symm
  | cons a s ih =>
    cases t with
    | nil => simp at hd
    | cons b t =>
      obtain ⟨hab, hst⟩ := List.cons.inj (by simpa only [List.map_cons] using hd)
      have hcoef : a.1 = b.1 := coeff_eq_on_overlap hs ht he
        List.mem_cons_self List.mem_cons_self (by
          rw [← hab, inf_idem]
          exact hne a List.mem_cons_self)
      have hab' : a = b := Prod.ext hcoef hab
      subst b
      congr 1
      apply ih (List.pairwise_cons.mp hs).2
        (fun c hc => hne c (List.mem_cons_of_mem _ hc))
        (List.pairwise_cons.mp ht).2 hst
      exact add_left_cancel he

/-- Equal functions become literally the same representation on their common refinement. -/
theorem common_eq_of_eval_eq {s t : SimpleRep X}
    (hs : IsDisjointCover s) (ht : IsDisjointCover t) (he : eval s = eval t) :
    commonLeft s t = commonRight s t := by
  have hl := commonLeft_isPartition hs ht
  have hr := commonRight_isPartition hs ht
  apply eq_of_eval_eq_of_domains_eq hl.1.1 hl.2 hr.1.1 (common_domains s t)
  rw [eval_commonLeft s ht, eval_commonRight hs t, he]

end SimpleRep

/-- Any two simple functions can be expressed on one shared clopen partition. -/
theorem IsSimple.exists_common_partition {f g : C X} (hf : IsSimple f) (hg : IsSimple g) :
    ∃ s t : SimpleRep X, s.IsPartition ∧ t.IsPartition ∧
      s.map Prod.snd = t.map Prod.snd ∧ s.eval = f ∧ t.eval = g := by
  obtain ⟨s, hs, rfl⟩ := hf.exists_partition
  obtain ⟨t, ht, rfl⟩ := hg.exists_partition
  exact ⟨s.commonLeft t, s.commonRight t, SimpleRep.commonLeft_isPartition hs.1 ht.1,
    SimpleRep.commonRight_isPartition hs.1 ht.1, SimpleRep.common_domains s t,
    SimpleRep.eval_commonLeft s ht.1, SimpleRep.eval_commonRight hs.1 t⟩

end LocaleLean.Integration
