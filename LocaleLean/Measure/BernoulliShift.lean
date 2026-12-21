/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import Mathlib.Dynamics.Ergodic.Ergodic
import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.MeasureTheory.Constructions.ProjectiveFamilyContent
import Mathlib.Probability.Independence.InfinitePi

/-! # Bernoulli shifts are ergodic

Sample independently from one law at every index in `ι`. An injective map
`e` of the indices acts on samples by `x ↦ x ∘ e`. If no index is periodic
under `e`, the action is ergodic. The one-sided and two-sided shifts are
examples.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal symmDiff

namespace BernoulliShift
variable {ι α : Type*} [MeasurableSpace α] (m : Measure α) [IsProbabilityMeasure m]

/-- Independent samples from `m` at each index. -/
noncomputable abbrev samples (ι : Type*) : Measure (ι → α) := Measure.infinitePi fun _ : ι => m

/-- Read the samples at new indices. -/
def reindex (e : ι → ι) (x : ι → α) : ι → α := x ∘ e

omit [MeasurableSpace α] in
theorem reindex_iterate (e : ι → ι) (k : ℕ) :
    (reindex (α := α) e)^[k] = reindex e^[k] := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ, ih, Function.iterate_succ']; rfl

theorem measurable_reindex (e : ι → ι) : Measurable (reindex (α := α) e) :=
  Measurable.of_eval fun i => measurable_pi_apply (e i)

theorem independent : iIndepFun (fun (i : ι) (x : ι → α) => x i) (samples m ι) :=
  iIndepFun_infinitePi (P := fun _ : ι => m) (X := fun _ => id) fun _ => measurable_id

theorem measurePreserving_reindex {e : ι → ι} (inj : Function.Injective e) :
    MeasurePreserving (reindex e) (samples m ι) (samples m ι) := by
  refine ⟨measurable_reindex e, ?_⟩
  have k := (iIndepFun_iff_map_fun_eq_infinitePi_map
    (fun i => measurable_pi_apply (e i))).mp ((independent m).precomp inj)
  have h (i) : (samples m ι).map (fun x => x (e i)) = m :=
    (measurePreserving_eval_infinitePi (fun _ : ι => m) (e i)).map_eq
  simp only [h] at k
  exact k

/-- An event that depends on finitely many samples is independent of itself read
at indices far away. -/
theorem cylinder_inter {e : ι → ι} (inj : Function.Injective e) {S : Finset ι}
    {B : Set (S → α)} (hB : MeasurableSet B) (far : ∀ i ∈ S, e i ∉ S) :
    samples m ι (cylinder S B ∩ reindex e ⁻¹' cylinder S B) =
      samples m ι (cylinder S B) * samples m ι (cylinder S B) := by
  classical
  let φ (y : S.image e → α) (i : S) : α := y ⟨e i, Finset.mem_image_of_mem e i.2⟩
  have mφ : Measurable φ := Measurable.of_eval fun i => measurable_pi_apply _
  have dis : Disjoint S (S.image e) := by
    rw [Finset.disjoint_right]
    intro j hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
    exact far i hi
  have ind := (independent m).indepFun_finset S (S.image e) dis fun i => measurable_pi_apply i
  have k := ind.measure_inter_preimage_eq_mul B (φ ⁻¹' B) hB (mφ hB)
  have mc : MeasurableSet (cylinder (α := fun _ : ι => α) S B) := .cylinder S hB
  conv_rhs => rw [← (measurePreserving_reindex m inj).measure_preimage mc.nullMeasurableSet]
  conv_rhs => lhs; rw [(measurePreserving_reindex m inj).measure_preimage mc.nullMeasurableSet]
  exact k

/-- **Bernoulli shifts are ergodic.** -/
theorem ergodic_reindex {e : ι → ι} (inj : Function.Injective e)
    (free : ∀ i, Function.Injective fun k : ℕ => e^[k] i) :
    Ergodic (reindex e) (samples m ι) := by
  classical
  have pres := measurePreserving_reindex m inj
  refine ⟨pres, ⟨fun A' nA inv' => ?_⟩⟩
  let μ := samples m ι
  obtain ⟨A, mA, eA⟩ := nA
  have inv : reindex e ⁻¹' A =ᵐ[μ] A :=
    (pres.quasiMeasurePreserving.preimage_ae_eq eA.symm).trans (inv'.trans eA)
  have dense : μ.MeasureDense (measurableCylinders fun _ : ι => α) :=
    .of_generateFrom_isSetAlgebra_finite _ isSetAlgebra_measurableCylinders
      generateFrom_measurableCylinders.symm
  have near (ε : ℝ) (pos : 0 < ε) : |μ.real A - μ.real A * μ.real A| ≤ 4 * ε := by
    obtain ⟨W, hW, close⟩ := dense.approx A mA (measure_ne_top _ _) ε pos
    obtain ⟨S, B, hB, rfl⟩ := (mem_measurableCylinders _).mp hW
    let W := cylinder (α := fun _ : ι => α) S B
    have mW : MeasurableSet W := .cylinder S hB
    have small : μ.real (A ∆ W) ≤ ε :=
      ENNReal.toReal_le_of_le_ofReal pos.le close.le
    obtain ⟨k, far⟩ : ∃ k : ℕ, ∀ i ∈ S, e^[k] i ∉ S := by
      have fin : (⋃ i ∈ S, (fun k : ℕ => e^[k] i) ⁻¹' S).Finite :=
        S.finite_toSet.biUnion fun i _ => S.finite_toSet.preimage (free i).injOn
      obtain ⟨k, hk⟩ := fin.exists_notMem
      exact ⟨k, fun i hi h => hk (Set.mem_biUnion hi h)⟩
    have pk : MeasurePreserving (reindex e^[k]) μ μ :=
      measurePreserving_reindex m (inj.iterate k)
    have invk : reindex e^[k] ⁻¹' A =ᵐ[μ] A := by
      rw [← reindex_iterate]
      exact pres.quasiMeasurePreserving.preimage_iterate_ae_eq k inv
    have small' : μ.real (A ∆ (reindex e^[k] ⁻¹' W)) ≤ ε := by
      have : μ (A ∆ (reindex e^[k] ⁻¹' W)) = μ (reindex e^[k] ⁻¹' (A ∆ W)) := by
        rw [Set.preimage_symmDiff]
        exact measure_congr (invk.symm.symmDiff Filter.EventuallyEqSet.rfl)
      rw [measureReal_def, this, pk.measure_preimage (mA.symmDiff mW).nullMeasurableSet]
      exact small
    have mix : μ.real (W ∩ reindex e^[k] ⁻¹' W) = μ.real W * μ.real W := by
      rw [measureReal_def, cylinder_inter m (inj.iterate k) hB far, ENNReal.toReal_mul]
      rfl
    have first : |μ.real A - μ.real (W ∩ reindex e^[k] ⁻¹' W)| ≤ 2 * ε := by
      refine (abs_measureReal_sub_le_measureReal_symmDiff mA.nullMeasurableSet
        (mW.inter (pk.measurable mW)).nullMeasurableSet).trans ?_
      have sub : A ∆ (W ∩ reindex e^[k] ⁻¹' W) ⊆ (A ∆ W) ∪ (A ∆ (reindex e^[k] ⁻¹' W)) := by
        intro x
        simp only [Set.mem_symmDiff, Set.mem_inter_iff, Set.mem_union]
        tauto
      have := (measureReal_mono sub).trans (measureReal_union_le (μ := μ) _ _)
      linarith
    have second : |μ.real A - μ.real W| ≤ ε :=
      (abs_measureReal_sub_le_measureReal_symmDiff mA.nullMeasurableSet
        mW.nullMeasurableSet).trans small
    rw [mix] at first
    have a0 : 0 ≤ μ.real A := measureReal_nonneg
    have a1 : μ.real A ≤ 1 := measureReal_le_one
    have w0 : 0 ≤ μ.real W := measureReal_nonneg
    have w1 : μ.real W ≤ 1 := measureReal_le_one
    rw [abs_le] at first second ⊢
    constructor <;> nlinarith
  have idem : μ.real A = μ.real A * μ.real A := by
    refine sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm (le_of_forall_pos_le_add fun ε pos => ?_)
      (abs_nonneg _)))
    have := near (ε / 4) (by positivity)
    linarith
  rw [Filter.eventuallyEmptyOrUniv_iff']
  by_cases z : μ A = 0
  · exact Or.inl (eA.trans (ae_eq_empty.mpr z))
  · have ne : μ.real A ≠ 0 := (ENNReal.toReal_ne_zero.mpr ⟨z, measure_ne_top _ _⟩)
    have one : μ.real A = 1 := mul_left_cancel₀ ne (idem.symm.trans (mul_one _).symm)
    refine Or.inr (eA.trans (ae_eq_univ.mpr ((prob_compl_eq_zero_iff mA).mpr ?_)))
    exact (ENNReal.toReal_eq_one_iff _).mp one

end BernoulliShift
