/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.L1Space

/-! # Finite observations and their L¹ tables

The cells are pairwise disjoint opens covering the top. We index only
positive-mass cells. The integral on each cell determines the unique
price of a table there. No functions on points occur.
-/

open scoped LocaleIntegral ENNReal
namespace LocaleLean.Integration
open LowerFunction SigmaValuation
noncomputable section
variable {X : Type*} [SigmaFrame X] {μ : SigmaValuation X} [IsFiniteValuation μ]

/-- A finite open partition with positive cell masses. -/
structure Observation (μ : SigmaValuation X) where
  Index : Type
  [finite : Fintype Index]
  cell : Index → X
  disjoint : Pairwise (fun i j => Disjoint (cell i) (cell j))
  cover : Finset.univ.sup cell = ⊤
  positive : ∀ i, μ (cell i) ≠ 0

attribute [instance] Observation.finite

namespace SignedLayer

def event (μ : SigmaValuation X) [IsFiniteValuation μ] (U : X) : L¹ₗ μ :=
  mk ⟨𝟙ₒ U, 0, by rw [layerIntegral_indicator]; exact μ.measure_ne_top _, by simp⟩

@[simp] theorem integralOn_event (U V : X) :
    (event μ U).integralOn V = (μ (U ⊓ V)).toReal := by
  rw [event, integralOn_mk, IntegrablePair.integralOn, layerValuation_indicator, restrict_apply]
  simp

theorem norm_event_le (U : X) : ‖event μ U‖ ≤ (μ U).toReal := by
  unfold event
  refine (norm_mk_le _).trans ?_
  simp only [IntegrablePair.cost, layerIntegral_indicator, layerIntegral_zero, add_zero, le_refl]

end SignedLayer

namespace Observation
open SignedLayer

omit [IsFiniteValuation μ] in
theorem sum_mass (P : Observation μ) (ρ : SigmaValuation X) :
    ∑ i, ρ (P.cell i) = ρ ⊤ := by
  classical
  have e (s : Finset P.Index) : ∑ i ∈ s, ρ (P.cell i) = ρ (s.sup P.cell) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      have hd : Disjoint (P.cell i) (s.sup P.cell) := by
        apply Finset.disjoint_sup_right.mpr
        intro j hj
        exact P.disjoint (by rintro rfl; contradiction)
      rw [Finset.sum_insert hi, ih, Finset.sup_insert, ρ.map_sup_of_Disjoint hd]
  exact (e _).trans (congrArg ρ P.cover)

omit [IsFiniteValuation μ] in
theorem sum_cells (P : Observation μ) (s : L¹ₗ μ) (U : X) :
    ∑ i, s.integralOn (P.cell i ⊓ U) = s.integralOn U := by
  have e (ρ : SigmaValuation X) (h : ∀ V, ρ V ≠ ⊤) :
      ∑ i, (ρ (P.cell i ⊓ U)).toReal = (ρ U).toReal := by
    rw [← ENNReal.toReal_sum (fun i _ => h _)]
    apply congrArg ENNReal.toReal
    simpa only [restrict_apply, inf_comm U, inf_top_eq, top_inf_eq] using P.sum_mass (ρ.restrict U)
  induction s using Quotient.inductionOn with
  | _ p =>
    change ∑ i, p.integralOn (P.cell i ⊓ U) = p.integralOn U
    simp only [IntegrablePair.integralOn, Finset.sum_sub_distrib,
      e _ p.pos_fin_on, e _ p.neg_fin_on]

omit [IsFiniteValuation μ] in
theorem sum_integral (P : Observation μ) (s : L¹ₗ μ) :
    ∑ i, s.integralOn (P.cell i) = s.integral := by
  simpa only [inf_top_eq, integral] using P.sum_cells s ⊤

def weight (P : Observation μ) (i : P.Index) : ℝ := (μ (P.cell i)).toReal

theorem weight_pos (P : Observation μ) (i : P.Index) : 0 < P.weight i :=
  ENNReal.toReal_pos (P.positive i) (μ.measure_ne_top _)

theorem weight_sum (P : Observation μ) : ∑ i, P.weight i = (μ ⊤).toReal := by
  unfold weight
  rw [← ENNReal.toReal_sum (fun _ _ => μ.measure_ne_top _), P.sum_mass]

def table (P : Observation μ) (a : P.Index → ℝ) : L¹ₗ μ :=
  ∑ i, a i • event μ (P.cell i)

def quote (P : Observation μ) (s : L¹ₗ μ) (i : P.Index) : ℝ :=
  s.integralOn (P.cell i) / P.weight i

theorem quote_mul (P : Observation μ) (s : L¹ₗ μ) (i : P.Index) :
    P.quote s i * P.weight i = s.integralOn (P.cell i) :=
  div_mul_cancel₀ _ (P.weight_pos i).ne'

theorem integralOn_table (P : Observation μ) (a : P.Index → ℝ) (U : X) :
    (P.table a).integralOn U = ∑ i, a i * (μ (P.cell i ⊓ U)).toReal := by
  rw [← integralOnL_apply, table, map_sum]
  simp only [integralOnL_apply, integralOn_smul, integralOn_event]

theorem table_on (P : Observation μ) (a : P.Index → ℝ) (i : P.Index)
    {U : X} (h : U ≤ P.cell i) : (P.table a).integralOn U = a i * (μ U).toReal := by
  classical
  rw [integralOn_table, Finset.sum_eq_single i]
  · rw [inf_eq_right.mpr h]
  · intro j _ hj
    rw [((P.disjoint hj).mono_right h).eq_bot, μ.map_bot, ENNReal.toReal_zero, mul_zero]
  · simp

@[simp] theorem quote_table (P : Observation μ) (a : P.Index → ℝ) : P.quote (P.table a) = a := by
  funext i
  rw [quote, P.table_on a i le_rfl]
  exact mul_div_cancel_right₀ _ (P.weight_pos i).ne'

theorem table_injective (P : Observation μ) : Function.Injective P.table :=
  Function.LeftInverse.injective P.quote_table

theorem table_sub (P : Observation μ) (a b : P.Index → ℝ) :
    P.table (fun i => a i - b i) = P.table a - P.table b := by
  simp only [table, sub_smul, Finset.sum_sub_distrib]

omit [IsFiniteValuation μ] in
theorem sum_abs_le (P : Observation μ) (s : L¹ₗ μ) :
    ∑ i, |s.integralOn (P.cell i)| ≤ ‖s‖ := by
  rw [← ENNReal.ofReal_le_ofReal_iff (norm_nonneg s), SignedLayer.ofReal_norm]
  refine le_iInf₂ fun p hp => ?_
  rw [← hp, ENNReal.ofReal_sum_of_nonneg (fun _ _ => abs_nonneg _)]
  refine le_trans (b := ∑ i, ((p.pos •ₗ μ) (P.cell i) + (p.neg •ₗ μ) (P.cell i)))
    (Finset.sum_le_sum (fun i _ => ?_)) ?_
  · exact (show ENNReal.ofReal |p.integralOn (P.cell i)| ≤
        (p.pos •ₗ μ) (P.cell i) + (p.neg •ₗ μ) (P.cell i) from by
      apply ENNReal.ofReal_le_of_le_toReal
      rw [ENNReal.toReal_add (p.pos_fin_on _) (p.neg_fin_on _), IntegrablePair.integralOn]
      exact (abs_sub _ _).trans (by simp))
  · rw [Finset.sum_add_distrib, P.sum_mass, P.sum_mass, layerValuation_top, layerValuation_top]
    exact le_rfl

theorem norm_table (P : Observation μ) (a : P.Index → ℝ) :
    ‖P.table a‖ = ∑ i, |a i| * P.weight i := by
  apply le_antisymm
  · refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (norm_event_le _) (abs_nonneg _)
  · refine le_trans ?_ (P.sum_abs_le (P.table a))
    apply Finset.sum_le_sum
    intro i _
    rw [P.table_on a i le_rfl, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
    exact le_rfl

end Observation
end
end LocaleLean.Integration
