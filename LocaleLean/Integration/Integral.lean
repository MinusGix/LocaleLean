/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.CommonRefinement
import LocaleLean.Measure.SigmaValuation
import Mathlib.Algebra.BigOperators.Ring.List

/-!
# The nonnegative simple integral

`simpleIntegral μ f hf` integrates a function admitting a finite nonnegative
rational characteristic representation. The result lies in `ℝ≥0∞`; no finiteness
assumption on `μ` is needed. Finite additivity proves invariance under common
refinement, and coefficient uniqueness proves independence of representation.

`weightedSum` is auxiliary: it clips negative coefficients through `ENNReal.ofReal`.
The public integral requires `IsNonnegSimple`, so it is not a signed integral.
The equivalence with nonnegativity in the analytic order is proved in `Integration.Order`.
-/

universe u

namespace LocaleLean.Integration

open Reals
open scoped ENNReal

variable {X : Type u} [SigmaFrame X]

namespace SimpleRep

/-- All coefficients of an expression are nonnegative. -/
def Nonneg (s : SimpleRep X) : Prop := ∀ a ∈ s, 0 ≤ a.1

/-- The finite weighted valuation sum; intended for partition representations. -/
noncomputable def weightedSum (μ : SigmaValuation X) (s : SimpleRep X) : ℝ≥0∞ :=
  (s.map fun a => ENNReal.ofReal (a.1 : ℝ) * μ a.2.elt).sum

@[simp] theorem weightedSum_nil (μ : SigmaValuation X) : weightedSum μ [] = 0 := rfl

@[simp] theorem weightedSum_cons (μ : SigmaValuation X) (a : ℚ × Clopen X)
    (s : SimpleRep X) :
    weightedSum μ (a :: s) = ENNReal.ofReal (a.1 : ℝ) * μ a.2.elt + weightedSum μ s := rfl

@[simp] theorem weightedSum_append (μ : SigmaValuation X) (s t : SimpleRep X) :
    weightedSum μ (s ++ t) = weightedSum μ s + weightedSum μ t := by
  simp [weightedSum, List.sum_append]

/-- Finite additivity on a disjoint family of clopens. -/
theorem sum_measure_eq_measure_cover (μ : SigmaValuation X) {s : SimpleRep X}
    (hs : s.Pairwise (fun a b => Disjoint a.2 b.2)) :
    (s.map fun a => μ a.2.elt).sum = μ (cover s).elt := by
  induction s with
  | nil => exact μ.map_bot.symm
  | cons a s ih =>
    obtain ⟨ha, hs⟩ := List.pairwise_cons.mp hs
    change μ a.2.elt + (s.map fun b => μ b.2.elt).sum = μ (a.2.elt ⊔ (cover s).elt)
    rw [ih hs]
    symm
    apply μ.map_sup_of_disjoint
    change (a.2 ⊓ cover s).elt = (⊥ : Clopen X).elt
    rw [(disjoint_cover a.2 ha).eq_bot]

private theorem weightedSum_row_left (μ : SigmaValuation X) (a : ℚ × Clopen X)
    {t : SimpleRep X} (ht : t.Pairwise (fun a b => Disjoint a.2 b.2)) :
    weightedSum μ (t.map fun b => (a.1, a.2 ⊓ b.2)) =
      ENNReal.ofReal (a.1 : ℝ) * μ (a.2 ⊓ cover t).elt := by
  have hp : (t.map fun b => (a.1, a.2 ⊓ b.2)).Pairwise
      (fun a b => Disjoint a.2 b.2) :=
    List.pairwise_map.mpr (ht.imp fun h => h.mono inf_le_right inf_le_right)
  have hm := sum_measure_eq_measure_cover μ hp
  rw [cover_map_inter (fun q _ => q) a t] at hm
  calc
    _ = ENNReal.ofReal (a.1 : ℝ) *
        ((t.map fun b => (a.1, a.2 ⊓ b.2)).map fun b => μ b.2.elt).sum := by
      simp only [weightedSum, List.map_map, Function.comp_def]
      exact List.sum_map_mul_left _ _ _
    _ = _ := by rw [hm]

/-- Refining a weighted cell by a partition preserves its contribution. -/
theorem weightedSum_refine_left (μ : SigmaValuation X) (s : SimpleRep X)
    {t : SimpleRep X} (ht : IsDisjointCover t) :
    weightedSum μ (refineWith (fun q _ => q) s t) = weightedSum μ s := by
  induction s with
  | nil => rfl
  | cons a s ih =>
    change weightedSum μ (t.map (fun b => (a.1, a.2 ⊓ b.2)) ++
      refineWith (fun q _ => q) s t) = _
    rw [weightedSum_append, weightedSum_row_left μ a ht.1, ht.2, inf_top_eq, ih]
    rfl

private theorem weightedSum_refine_cons_right (μ : SigmaValuation X) (c : ℚ → ℚ → ℚ)
    (s t : SimpleRep X) (b : ℚ × Clopen X) :
    weightedSum μ (refineWith c s (b :: t)) =
      weightedSum μ (s.map fun a => (c a.1 b.1, a.2 ⊓ b.2)) +
        weightedSum μ (refineWith c s t) := by
  induction s with
  | nil => simp [refineWith]
  | cons a s ih =>
    simp only [refineWith, List.flatMap_cons, List.map_cons, weightedSum_append,
      weightedSum_cons] at ih ⊢
    rw [ih]
    ac_rfl

/-- Transpose the finite intersection grid. -/
theorem weightedSum_refine_swap (μ : SigmaValuation X) (c : ℚ → ℚ → ℚ)
    (s t : SimpleRep X) :
    weightedSum μ (refineWith c s t) =
      weightedSum μ (refineWith (fun r q => c q r) t s) := by
  induction s with
  | nil =>
    have h : refineWith (fun r q => c q r) t [] = [] :=
      List.flatMap_eq_nil_iff.mpr (fun _ _ => rfl)
    rw [h]
    rfl
  | cons a s ih =>
    change weightedSum μ (t.map (fun b => (c a.1 b.1, a.2 ⊓ b.2)) ++
      refineWith c s t) = _
    rw [weightedSum_append, weightedSum_refine_cons_right, ih]
    simp only [inf_comm]

@[simp] theorem weightedSum_removeEmpty (μ : SigmaValuation X) (s : SimpleRep X) :
    weightedSum μ (removeEmpty s) = weightedSum μ s := by
  classical
  induction s with
  | nil => rfl
  | cons a s ih =>
    by_cases ha : a.2 = ⊥
    · simpa [removeEmpty, weightedSum_cons, ha, μ.map_bot] using ih
    · simpa [removeEmpty, ha] using
        congrArg (ENNReal.ofReal (a.1 : ℝ) * μ a.2.elt + ·) ih

theorem weightedSum_commonLeft (μ : SigmaValuation X) (s : SimpleRep X)
    {t : SimpleRep X} (ht : IsDisjointCover t) :
    weightedSum μ (commonLeft s t) = weightedSum μ s := by
  rw [commonLeft, weightedSum_removeEmpty, weightedSum_refine_left μ s ht]

theorem weightedSum_commonRight (μ : SigmaValuation X) {s : SimpleRep X}
    (hs : IsDisjointCover s) (t : SimpleRep X) :
    weightedSum μ (commonRight s t) = weightedSum μ t := by
  rw [commonRight, weightedSum_removeEmpty, weightedSum_refine_swap]
  exact weightedSum_refine_left μ t hs

/-- The weighted sum depends on the function, not its partition representation. -/
theorem weightedSum_eq_of_eval_eq (μ : SigmaValuation X) {s t : SimpleRep X}
    (hs : IsDisjointCover s) (ht : IsDisjointCover t) (he : eval s = eval t) :
    weightedSum μ s = weightedSum μ t := by
  rw [← weightedSum_commonLeft μ s ht, common_eq_of_eval_eq hs ht he,
    weightedSum_commonRight μ hs t]

theorem Nonneg.addTerm {s : SimpleRep X} (hs : Nonneg s) {q : ℚ} (hq : 0 ≤ q)
    (S : Clopen X) : Nonneg (addTerm q S s) := by
  intro a ha
  obtain ⟨b, hb, ha⟩ := List.mem_flatMap.mp ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl
  · exact add_nonneg hq (hs b hb)
  · exact hs b hb

theorem Nonneg.normalizeRaw {s : SimpleRep X} (hs : Nonneg s) : Nonneg (normalizeRaw s) := by
  induction s with
  | nil => simp [SimpleRep.normalizeRaw, Nonneg]
  | cons a s ih =>
    exact (ih fun b hb => hs b (List.mem_cons_of_mem _ hb)).addTerm
      (hs a List.mem_cons_self) a.2

private theorem measure_split (μ : SigmaValuation X) (T S : Clopen X) :
    μ T.elt = μ (T ⊓ S).elt + μ (T ⊓ Sᶜ).elt := by
  have hdis : Disjoint (T ⊓ S) (T ⊓ Sᶜ) :=
    disjoint_compl_right.mono inf_le_right inf_le_right
  have hsup : (T ⊓ S) ⊔ (T ⊓ Sᶜ) = T := by
    rw [← inf_sup_left, sup_compl_eq_top, inf_top_eq]
  have h := μ.map_sup_of_disjoint (x := (T ⊓ S).elt) (y := (T ⊓ Sᶜ).elt) (by
    change ((T ⊓ S) ⊓ (T ⊓ Sᶜ)).elt = (⊥ : Clopen X).elt
    rw [hdis.eq_bot])
  change μ ((T ⊓ S) ⊔ (T ⊓ Sᶜ)).elt = _ at h
  rw [hsup] at h
  exact h

private theorem weightedSum_addTerm_aux (μ : SigmaValuation X) {q : ℚ} (hq : 0 ≤ q)
    (S : Clopen X) {s : SimpleRep X} (hs : Nonneg s) :
    weightedSum μ (addTerm q S s) =
      weightedSum μ (s.map fun a => (q, a.2 ⊓ S)) + weightedSum μ s := by
  induction s with
  | nil => simp [addTerm]
  | cons a s ih =>
    have hqR : (0 : ℝ) ≤ q := by exact_mod_cast hq
    have haR : (0 : ℝ) ≤ a.1 := by exact_mod_cast hs a List.mem_cons_self
    change ENNReal.ofReal ((q + a.1 : ℚ) : ℝ) * μ (a.2 ⊓ S).elt +
      (ENNReal.ofReal (a.1 : ℝ) * μ (a.2 ⊓ Sᶜ).elt + weightedSum μ (addTerm q S s)) =
      (ENNReal.ofReal (q : ℝ) * μ (a.2 ⊓ S).elt + weightedSum μ (s.map _)) +
        (ENNReal.ofReal (a.1 : ℝ) * μ a.2.elt + weightedSum μ s)
    rw [ih (fun b hb => hs b (List.mem_cons_of_mem _ hb)), Rat.cast_add,
      ENNReal.ofReal_add hqR haR, measure_split μ a.2 S, add_mul, mul_add]
    ac_rfl

theorem weightedSum_addTerm (μ : SigmaValuation X) {q : ℚ} (hq : 0 ≤ q)
    (S : Clopen X) {s : SimpleRep X} (hs : IsDisjointCover s) (hn : Nonneg s) :
    weightedSum μ (addTerm q S s) =
      ENNReal.ofReal (q : ℝ) * μ S.elt + weightedSum μ s := by
  rw [weightedSum_addTerm_aux μ hq S hn]
  have hr := weightedSum_row_left μ (q, S) hs.1
  rw [hs.2, inf_top_eq] at hr
  have hr' : weightedSum μ (s.map fun a => (q, a.2 ⊓ S)) =
      ENNReal.ofReal (q : ℝ) * μ S.elt := by simpa only [inf_comm] using hr
  rw [hr']

/-- Nonnegative overlapping expressions can be integrated without normalization. -/
theorem weightedSum_normalizeRaw (μ : SigmaValuation X) {s : SimpleRep X} (hs : Nonneg s) :
    weightedSum μ (normalizeRaw s) = weightedSum μ s := by
  induction s with
  | nil => simp [normalizeRaw, weightedSum]
  | cons a s ih =>
    have hn : Nonneg s := fun b hb => hs b (List.mem_cons_of_mem _ hb)
    change weightedSum μ (addTerm a.1 a.2 (normalizeRaw s)) = _
    rw [weightedSum_addTerm μ (hs a List.mem_cons_self) a.2
      (normalizeRaw_isDisjointCover s) hn.normalizeRaw, ih hn]
    rfl

theorem Nonneg.append {s t : SimpleRep X} (hs : Nonneg s) (ht : Nonneg t) : Nonneg (s ++ t) := by
  intro a ha
  exact (List.mem_append.mp ha).elim (hs a) (ht a)

theorem Nonneg.scale {s : SimpleRep X} (hs : Nonneg s) {q : ℚ} (hq : 0 ≤ q) :
    Nonneg (SimpleRep.scale q s) := by
  intro a ha
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
  exact mul_nonneg hq (hs b hb)

theorem weightedSum_scale (μ : SigmaValuation X) {q : ℚ} (hq : 0 ≤ q) (s : SimpleRep X) :
    weightedSum μ (scale q s) = ENNReal.ofReal (q : ℝ) * weightedSum μ s := by
  have hqR : (0 : ℝ) ≤ q := by exact_mod_cast hq
  induction s with
  | nil => simp [scale]
  | cons a s ih =>
    change ENNReal.ofReal ((q * a.1 : ℚ) : ℝ) * μ a.2.elt + weightedSum μ (scale q s) = _
    rw [ih, weightedSum_cons, Rat.cast_mul, ENNReal.ofReal_mul hqR, mul_add, mul_assoc]

end SimpleRep

/-- A function admitting a nonnegative rational partition representation.
`Integration.Order` identifies this with analytically nonnegative simple functions. -/
def IsNonnegSimple (f : C X) : Prop :=
  ∃ s : SimpleRep X, s.IsDisjointCover ∧ s.Nonneg ∧ s.eval = f

namespace IsNonnegSimple

theorem isSimple {f : C X} (hf : IsNonnegSimple f) : IsSimple f := by
  obtain ⟨s, _, _, he⟩ := hf
  exact ⟨s, he⟩

/-- Overlapping nonnegative expressions can be normalized to define the integral. -/
theorem of_rep {s : SimpleRep X} (hs : s.Nonneg) : IsNonnegSimple s.eval :=
  ⟨s.normalizeRaw, s.normalizeRaw_isDisjointCover, hs.normalizeRaw, s.eval_normalizeRaw⟩

@[simp] theorem zero : IsNonnegSimple (0 : C X) := by
  simpa using of_rep (s := ([] : SimpleRep X)) (by simp [SimpleRep.Nonneg])

theorem smul_char {q : ℚ} (hq : 0 ≤ q) (S : Clopen X) : IsNonnegSimple ((q : ℝ) • S.χ) := by
  simpa using of_rep (s := [(q, S)]) (by simpa [SimpleRep.Nonneg] using hq)

@[simp] theorem char (S : Clopen X) : IsNonnegSimple S.χ := by
  simpa using smul_char (q := 1) (by norm_num) S

theorem ofRat {q : ℚ} (hq : 0 ≤ q) : IsNonnegSimple (C.ofReal (q : ℝ) : C X) := by
  simpa [C.smul_def] using smul_char hq (⊤ : Clopen X)

theorem add {f g : C X} (hf : IsNonnegSimple f) (hg : IsNonnegSimple g) :
    IsNonnegSimple (f + g) := by
  obtain ⟨s, _, hs, rfl⟩ := hf
  obtain ⟨t, _, ht, rfl⟩ := hg
  simpa only [SimpleRep.eval_append] using of_rep (hs.append ht)

theorem rat_smul {f : C X} (hf : IsNonnegSimple f) {q : ℚ} (hq : 0 ≤ q) :
    IsNonnegSimple ((q : ℝ) • f) := by
  obtain ⟨s, _, hs, rfl⟩ := hf
  simpa only [SimpleRep.eval_scale] using of_rep (hs.scale hq)

end IsNonnegSimple

/-- The nonnegative simple integral, independent of the chosen representation. -/
noncomputable def simpleIntegral (μ : SigmaValuation X) (f : C X) (hf : IsNonnegSimple f) :
    ℝ≥0∞ := SimpleRep.weightedSum μ hf.choose

/-- Compute the integral using any partition representation of the function. -/
theorem simpleIntegral_eq_weightedSum (μ : SigmaValuation X) {f : C X}
    (hf : IsNonnegSimple f) {s : SimpleRep X} (hs : s.IsDisjointCover) (he : s.eval = f) :
    simpleIntegral μ f hf = s.weightedSum μ :=
  SimpleRep.weightedSum_eq_of_eval_eq μ hf.choose_spec.1 hs
    (hf.choose_spec.2.2.trans he.symm)

/-- Compute directly from a nonnegative expression, even with overlapping domains. -/
theorem simpleIntegral_eq_weightedSum_of_nonneg (μ : SigmaValuation X) {f : C X}
    (hf : IsNonnegSimple f) {s : SimpleRep X} (hs : s.Nonneg) (he : s.eval = f) :
    simpleIntegral μ f hf = s.weightedSum μ := by
  rw [simpleIntegral_eq_weightedSum μ hf (s.normalizeRaw_isDisjointCover)
    (s.eval_normalizeRaw.trans he), SimpleRep.weightedSum_normalizeRaw μ hs]

/-- Finite additivity of the nonnegative simple integral. -/
theorem simpleIntegral_add (μ : SigmaValuation X) {f g : C X}
    (hf : IsNonnegSimple f) (hg : IsNonnegSimple g) :
    simpleIntegral μ (f + g) (hf.add hg) = simpleIntegral μ f hf + simpleIntegral μ g hg := by
  let s : SimpleRep X := hf.choose
  have hs : s.IsDisjointCover := hf.choose_spec.1
  have hn : s.Nonneg := hf.choose_spec.2.1
  have he : s.eval = f := hf.choose_spec.2.2
  let t : SimpleRep X := hg.choose
  have ht : t.IsDisjointCover := hg.choose_spec.1
  have hm : t.Nonneg := hg.choose_spec.2.1
  have he' : t.eval = g := hg.choose_spec.2.2
  rw [simpleIntegral_eq_weightedSum_of_nonneg μ _ (hn.append hm)
    (by rw [SimpleRep.eval_append, he, he']),
    SimpleRep.weightedSum_append, simpleIntegral_eq_weightedSum μ _ hs he,
    simpleIntegral_eq_weightedSum μ _ ht he']

/-- Homogeneity for nonnegative rational scalars, including zero and infinite integrals. -/
theorem simpleIntegral_rat_smul (μ : SigmaValuation X) {f : C X}
    (hf : IsNonnegSimple f) {q : ℚ} (hq : 0 ≤ q) :
    simpleIntegral μ ((q : ℝ) • f) (hf.rat_smul hq) =
      ENNReal.ofReal (q : ℝ) * simpleIntegral μ f hf := by
  let s : SimpleRep X := hf.choose
  have hs : s.IsDisjointCover := hf.choose_spec.1
  have hn : s.Nonneg := hf.choose_spec.2.1
  have he : s.eval = f := hf.choose_spec.2.2
  rw [simpleIntegral_eq_weightedSum_of_nonneg μ _ (hn.scale hq)
    (by rw [SimpleRep.eval_scale, he]), SimpleRep.weightedSum_scale μ hq,
    simpleIntegral_eq_weightedSum μ _ hs he]

@[simp] theorem simpleIntegral_zero (μ : SigmaValuation X) :
    simpleIntegral μ 0 IsNonnegSimple.zero = 0 := by
  rw [simpleIntegral_eq_weightedSum μ _
    (SimpleRep.normalizeRaw_isDisjointCover ([] : SimpleRep X)) (by simp)]
  simp [SimpleRep.normalizeRaw, SimpleRep.weightedSum]

/-- The defining indicator formula, valid also for infinite cell measure. -/
theorem simpleIntegral_smul_char (μ : SigmaValuation X) {q : ℚ} (hq : 0 ≤ q)
    (S : Clopen X) :
    simpleIntegral μ ((q : ℝ) • S.χ) (IsNonnegSimple.smul_char hq S) =
      ENNReal.ofReal (q : ℝ) * μ S.elt := by
  rw [simpleIntegral_eq_weightedSum μ _
    (SimpleRep.normalizeRaw_isDisjointCover [(q, S)]) (by simp)]
  simp [SimpleRep.normalizeRaw, SimpleRep.addTerm, SimpleRep.weightedSum]

@[simp] theorem simpleIntegral_char (μ : SigmaValuation X) (S : Clopen X) :
    simpleIntegral μ S.χ (IsNonnegSimple.char S) = μ S.elt := by
  simpa using simpleIntegral_smul_char μ (q := 1) (by norm_num) S

theorem simpleIntegral_ofRat (μ : SigmaValuation X) {q : ℚ} (hq : 0 ≤ q) :
    simpleIntegral μ (C.ofReal (q : ℝ)) (IsNonnegSimple.ofRat hq) =
      ENNReal.ofReal (q : ℝ) * μ ⊤ := by
  simpa [C.smul_def] using simpleIntegral_smul_char μ hq (⊤ : Clopen X)

end LocaleLean.Integration
