/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Universal.RandomPart
import Mathlib.Data.Set.Finite.List
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Measure.Decomposition.IntegralRNDeriv
import Mathlib.Probability.Martingale.Convergence

/-! # Two universal priors agree in the end

Let `M` and `P` be laws on sequences over a finite alphabet that dominate each other up to
constants, such as the universal laws of two machines.

* `ratio_tendsto`: the ratio of the masses that `P` and `M` give to the first `n` terms tends,
  almost everywhere, to the density `dP/dM`. So a second machine is a density on the common random
  part.
* `next_sub_tendsto`: almost everywhere the probabilities that `P` and `M` give to the next true
  term have a difference that tends to zero.

By domination "almost everywhere" may be read in any law of the class (`predictions_merge`). So
what is special to one machine, including any attack that needs that machine, dies out in every
world of the class. There is no computable bound for how long this takes: see
`exists_late_disagreement` in `LateTraitor.lean`.
-/

open scoped ENNReal
open MeasureTheory Finset Filter

namespace Universal

variable {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α] [Finite α]

/-- What is known after `n` terms. -/
def firstTerms : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → α)) where
  seq n := MeasurableSpace.comap (fun ω => pre ω n) ⊤
  mono' m n h := by
    rintro _ ⟨A, -, rfl⟩
    refine ⟨{x | x.take m ∈ A}, trivial, ?_⟩
    ext ω
    simp [take_pre ω h]
  le' n := by
    rintro _ ⟨A, -, rfl⟩
    have : (fun ω : ℕ → α => pre ω n) ⁻¹' A = ⋃ x ∈ {x ∈ A | x.length = n}, cyl x := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_iUnion, cyl, Set.mem_ofPred_eq, exists_prop]
      constructor
      · exact fun h => ⟨pre ω n, ⟨h, length_pre ω n⟩, by rw [length_pre]⟩
      · rintro ⟨x, ⟨h, rfl⟩, e⟩
        rwa [e]
    rw [this]
    exact .biUnion (Set.to_countable _) fun x _ => measurableSet_cyl x

theorem iSup_firstTerms :
    ⨆ n, firstTerms (α := α) n = (inferInstance : MeasurableSpace (ℕ → α)) := by
  refine le_antisymm (iSup_le firstTerms.le) ?_
  refine iSup_le fun i => ?_
  rintro _ ⟨A, -, rfl⟩
  refine (le_iSup (fun n => firstTerms n) (i + 1)) _ ⟨{x | ∃ a ∈ A, x[i]? = some a}, trivial, ?_⟩
  ext ω
  simp [pre]

variable {P M : Measure (ℕ → α)} [IsProbabilityMeasure P] [IsProbabilityMeasure M]

/-- The probability of the true next term `ω n`, given the terms before it. -/
noncomputable def next (P : Measure (ℕ → α)) (ω : ℕ → α) (n : ℕ) : ℝ :=
  P.real (cyl (pre ω (n + 1))) / P.real (cyl (pre ω n))

omit [MeasurableSingletonClass α] [Finite α] [IsProbabilityMeasure M] in
theorem next_nonneg {ω : ℕ → α} (n : ℕ) : 0 ≤ next M ω n :=
  div_nonneg measureReal_nonneg measureReal_nonneg

omit [MeasurableSingletonClass α] [Finite α] in
theorem next_le_one {ω : ℕ → α} (n : ℕ) : next M ω n ≤ 1 :=
  div_le_one_of_le₀ (measureReal_mono (cyl_pre_anti ω (Nat.le_succ n))) measureReal_nonneg

variable (P M)

/-- The ratio of the masses of the first `n` terms. -/
noncomputable def ratio (n : ℕ) (ω : ℕ → α) : ℝ :=
  P.real (cyl (pre ω n)) / M.real (cyl (pre ω n))

variable {P M}

omit [IsProbabilityMeasure P] [IsProbabilityMeasure M] in
theorem ratio_measurable (n : ℕ) : StronglyMeasurable[firstTerms n] (ratio P M n) := by
  refine Measurable.stronglyMeasurable ?_
  exact (measurable_from_top (f := fun x => P.real (cyl x) / M.real (cyl x))).comp
    (comap_measurable _)

omit [MeasurableSingletonClass α] [Finite α] [IsProbabilityMeasure P] [IsProbabilityMeasure M] in
theorem ratio_eq_of_mem {x : List α} {ω : ℕ → α} (h : ω ∈ cyl x) :
    ratio P M x.length ω = P.real (cyl x) / M.real (cyl x) := by
  have e : pre ω x.length = x := h
  rw [ratio, e]

omit [MeasurableSingletonClass α] [Finite α] [IsProbabilityMeasure P] in
theorem real_le_of_le {c : ℝ≥0∞} (hc : c ≠ ∞) (h : P ≤ c • M) (S : Set (ℕ → α)) :
    P.real S ≤ c.toReal * M.real S := by
  have := ENNReal.toReal_mono (ENNReal.mul_ne_top hc (MeasureTheory.measure_ne_top M S)) (h S)
  exact this.trans_eq (ENNReal.toReal_mul)

omit [MeasurableSingletonClass α] [Finite α] [IsProbabilityMeasure P] [IsProbabilityMeasure M] in
theorem ratio_nonneg (n : ℕ) (ω : ℕ → α) : 0 ≤ ratio P M n ω :=
  div_nonneg measureReal_nonneg measureReal_nonneg

omit [MeasurableSingletonClass α] [Finite α] [IsProbabilityMeasure P] in
theorem ratio_le {c : ℝ≥0∞} (hc : c ≠ ∞) (h : P ≤ c • M) (n : ℕ) (ω : ℕ → α) :
    ratio P M n ω ≤ c.toReal :=
  div_le_of_le_mul₀ measureReal_nonneg ENNReal.toReal_nonneg (real_le_of_le hc h _)

omit [IsProbabilityMeasure P] in
theorem ratio_integrable {c : ℝ≥0∞} (hc : c ≠ ∞) (h : P ≤ c • M) (n : ℕ) :
    Integrable (ratio P M n) M := by
  refine Integrable.of_bound ((ratio_measurable n).mono (firstTerms.le n)).aestronglyMeasurable
    c.toReal (.of_forall fun ω => ?_)
  rw [Real.norm_of_nonneg (ratio_nonneg n ω)]
  exact ratio_le hc h n ω

/-- On events about the first `n` terms the ratio integrates to `P`. -/
theorem setIntegral_ratio {c : ℝ≥0∞} (hc : c ≠ ∞) (h : P ≤ c • M) (n : ℕ) {S : Set (ℕ → α)}
    (hS : MeasurableSet[firstTerms n] S) : ∫ ω in S, ratio P M n ω ∂M = P.real S := by
  classical
  obtain ⟨A, -, rfl⟩ := hS
  let F : Finset (List α) := (List.finite_length_eq α n).toFinset.filter (· ∈ A)
  have hF {x : List α} : x ∈ F ↔ x.length = n ∧ x ∈ A := by simp [F]
  have e : (fun ω => pre ω n) ⁻¹' A = ⋃ x ∈ F, cyl x := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_iUnion, hF, exists_prop]
    constructor
    · exact fun h => ⟨pre ω n, ⟨length_pre ω n, h⟩, by simp [cyl]⟩
    · rintro ⟨x, ⟨rfl, h⟩, k⟩
      rwa [show pre ω x.length = x from k]
  have disj : Set.PairwiseDisjoint (F : Set (List α)) cyl := by
    intro x hx y hy ne
    refine Set.disjoint_left.mpr fun ω (a : pre ω _ = x) (b : pre ω _ = y) => ne ?_
    rw [(hF.mp hx).1] at a
    rw [(hF.mp hy).1] at b
    exact a.symm.trans b
  rw [e, integral_biUnion_finset F (fun x _ => measurableSet_cyl x) disj
    fun x _ => (ratio_integrable hc h n).integrableOn,
    measureReal_biUnion_finset disj fun x _ => measurableSet_cyl x]
  refine sum_congr rfl fun x hx => ?_
  have k : Set.EqOn (ratio P M n) (fun _ => P.real (cyl x) / M.real (cyl x)) (cyl x) :=
    fun ω hω => by rw [← ratio_eq_of_mem hω, (hF.mp hx).1]
  rw [setIntegral_congr_fun (measurableSet_cyl x) k, setIntegral_const, smul_eq_mul]
  by_cases z : M.real (cyl x) = 0
  · have := real_le_of_le hc h (cyl x)
    rw [z, mul_zero] at this
    rw [z, zero_mul, le_antisymm this measureReal_nonneg]
  · field_simp

/-- **A second machine is a density.** The ratio of the masses tends to `dP/dM`. -/
theorem ratio_tendsto {c : ℝ≥0∞} (hc : c ≠ ∞) (h : P ≤ c • M) :
    ∀ᵐ ω ∂M, Tendsto (fun n => ratio P M n ω) atTop (nhds (P.rnDeriv M ω).toReal) := by
  have ac : P ≪ M := Measure.absolutelyContinuous_of_le_smul h
  let f : (ℕ → α) → ℝ := fun ω => (P.rnDeriv M ω).toReal
  have fi : Integrable f M := Measure.integrable_toReal_rnDeriv
  have ce (n : ℕ) : ratio P M n =ᵐ[M] M[f | firstTerms n] := by
    refine ae_eq_condExp_of_forall_setIntegral_eq (firstTerms.le n) fi
      (fun S _ _ => (ratio_integrable hc h n).integrableOn) (fun S hS _ => ?_)
      (ratio_measurable n).aestronglyMeasurable
    rw [setIntegral_ratio hc h n hS, Measure.setIntegral_toReal_rnDeriv ac]
  have lim := tendsto_ae_condExp (μ := M) (ℱ := firstTerms) f
  have sm : StronglyMeasurable f :=
    (Measure.measurable_rnDeriv P M).ennreal_toReal.stronglyMeasurable
  have full : M[f | ⨆ n, firstTerms n] = f := by
    rw [iSup_firstTerms]
    exact condExp_of_stronglyMeasurable le_rfl sm fi
  rw [full] at lim
  filter_upwards [lim, ae_all_iff.mpr ce] with ω a b
  exact a.congr fun n => (b n).symm

omit [MeasurableSingletonClass α] in
/-- Almost every sequence keeps positive mass. -/
theorem ae_pos (M : Measure (ℕ → α)) [IsProbabilityMeasure M] :
    ∀ᵐ ω ∂M, ∀ n, 0 < M.real (cyl (pre ω n)) := by
  have key (x : List α) : ∀ᵐ ω ∂M, ω ∈ cyl x → M (cyl x) ≠ 0 := by
    by_cases h : M (cyl x) = 0
    · filter_upwards [compl_mem_ae_iff.mpr h] with ω hω k using absurd k hω
    · exact .of_forall fun _ _ => h
  filter_upwards [ae_all_iff.mpr key] with ω h n
  exact ENNReal.toReal_pos (h _ (mem_cyl_pre.mpr fun _ _ => rfl)) (MeasureTheory.measure_ne_top _ _)

/-- **Two laws that dominate each other agree in the end** on the probability of the next true
term. -/
theorem next_sub_tendsto {c d : ℝ≥0∞} (hc : c ≠ ∞) (h : P ≤ c • M) (hd : d ≠ ∞)
    (k : M ≤ d • P) : ∀ᵐ ω ∂M, Tendsto
      (fun n => next P ω n - next M ω n) atTop (nhds 0) := by
  filter_upwards [ratio_tendsto hc h, ae_pos M] with ω lim pos
  set L := (P.rnDeriv M ω).toReal
  have low (n : ℕ) : 1 ≤ d.toReal * ratio P M n ω := by
    rw [ratio, ← mul_div_assoc, one_le_div (pos n)]
    exact real_le_of_le hd k _
  have L0 : L ≠ 0 := fun e => by
    have := ge_of_tendsto' (lim.const_mul d.toReal) low
    rw [e, mul_zero] at this
    linarith
  have one : Tendsto (fun n => ratio P M (n + 1) ω / ratio P M n ω - 1) atTop (nhds 0) := by
    have := ((lim.comp (tendsto_add_atTop_nat 1)).div lim L0).sub_const 1
    rwa [div_self L0, sub_self] at this
  refine squeeze_zero_norm (fun n => ?_) (tendsto_norm_zero.comp one)
  have rp (n : ℕ) : ratio P M n ω ≠ 0 := fun e => by
    have := low n
    rw [e, mul_zero] at this
    linarith
  have pp (n : ℕ) : P.real (cyl (pre ω n)) ≠ 0 := fun e => rp n (by rw [ratio, e, zero_div])
  have eq : next P ω n - next M ω n =
      next M ω n * (ratio P M (n + 1) ω / ratio P M n ω - 1) := by
    have a := (pos n).ne'
    have b := (pos (n + 1)).ne'
    have c := pp n
    unfold ratio next
    field_simp
  rw [eq, norm_mul, Real.norm_of_nonneg (next_nonneg n)]
  exact mul_le_of_le_one_left (norm_nonneg _) (next_le_one n)

/-- **Universal laws of two machines agree in the end**, in every world of the class. -/
theorem predictions_merge {C : Set (Measure (ℕ → α))} (hP : IsUniversalLaw C P)
    (hM : IsUniversalLaw C M) {Q : Measure (ℕ → α)} (hQ : Q ∈ C) : ∀ᵐ ω ∂Q, Tendsto
      (fun n => next P ω n - next M ω n) atTop (nhds 0) := by
  obtain ⟨c, hc, h⟩ := hM.2 P hP.1
  obtain ⟨d, hd, k⟩ := hP.2 M hM.1
  exact (hM.ac hQ).ae_le (next_sub_tendsto hc h hd k)

end Universal
