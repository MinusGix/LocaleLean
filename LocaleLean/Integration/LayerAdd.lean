/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.Layer
import LocaleLean.LowerReals.Approximation

/-! # Pointfree additivity of horizontal integration

On U a payment of c translates the width profile upward. At each threshold,
modularity counts the old profile on U as the overlap. Integrating this identity
gives the step case, with cancellation only when the overlap is finite.
Increasing approximation by open steps then gives arbitrary addition.
-/

namespace LocaleLean.Integration
open LowerFunction Horizontal
open scoped ENNReal
noncomputable section
variable {X : Type*} [SigmaFrame X] (μ : SigmaValuation X)

@[simp] theorem layerIntegral_zero : layerIntegral μ 0 = 0 :=
  layerIntegral_bot μ

/-- When adding a step, the overlap at height q is the old threshold inside U.
Keep its area on both sides until we know it can be cancelled. -/
private theorem step_balance (f : LowerFunction X) {c : ℚ} (hc : 0 ≤ c) (U : X) :
    layerIntegral μ (f + step c U) + layerValuation μ f U =
      layerIntegral μ f + ENNReal.ofReal (c : ℝ) * μ U + layerValuation μ f U := by
  let w (q : ℚ) := μ (U ⊓ f.above q)
  have hw : Antitone w := fun _ _ h => μ.mono (inf_le_inf_left _ (f.antitone h))
  have ha (g : LowerFunction X) : Antitone (fun q => μ (g.above q)) :=
    fun _ _ h => μ.mono (g.antitone h)
  have hs : Antitone (fun q => w (q - c)) := fun _ _ h => hw (sub_le_sub_right h c)
  have shift : area (fun q => w (q - c)) = ENNReal.ofReal (c : ℝ) * μ U + area w := by
    apply area_shift hc (fun _ => μ.mono inf_le_left)
    intro q hq
    simp [f.negative _ hq]
  change area (fun q => μ ((f + step c U).above q)) + area w =
    area (fun q => μ (f.above q)) + _ + area w
  rw [add_assoc, ← shift, ← area_add (ha _) hw, ← area_add (ha _) hs]
  congr 1
  funext q
  have overlap : f.above q ⊓ (U ⊓ f.above (q - c)) = U ⊓ f.above q := by
    rw [inf_left_comm, inf_eq_left.mpr (f.antitone (sub_le_self _ hc))]
  rw [add_step_above]
  have h := μ.modular (f.above q) (U ⊓ f.above (q - c))
  rw [overlap] at h
  exact h.symm

/-- Integrating one extra payment on an arbitrary open. -/
theorem layerIntegral_add_step (f : LowerFunction X) {c : ℚ} (hc : 0 ≤ c) (U : X) :
    layerIntegral μ (f + step c U) = layerIntegral μ f + ENNReal.ofReal (c : ℝ) * μ U := by
  by_cases h : layerIntegral μ f = ∞
  · have ht : layerIntegral μ (f + step c U) = ∞ :=
      top_le_iff.mp (h ▸ layerIntegral_mono μ (le_add_self f (step c U)))
    simp [ht, h]
  have hu : layerValuation μ f U ≤ layerIntegral μ f :=
    (layerValuation μ f).le_map_top U |>.trans_eq (layerValuation_top μ f)
  exact (ENNReal.add_left_inj (ne_top_of_le_ne_top h hu)).mp (step_balance μ f hc U)

/-- Horizontal integration is additive for every σ-valuation, including
infinite mass and unbounded lower-real integrands. -/
theorem layerIntegral_add (f g : LowerFunction X) :
    layerIntegral μ (f + g) = layerIntegral μ f + layerIntegral μ g := by
  induction g using LowerFunction.induction_on with
  | zero => simp
  | add_step g c U hc ih =>
    rw [← add_assoc, layerIntegral_add_step μ _ hc, layerIntegral_add_step μ _ hc,
      ih, add_assoc]
  | limit g hg ih =>
    have hm : Monotone (fun i => f + g i) := fun _ _ h => add_mono le_rfl (hg h)
    rw [add_supSeq, layerIntegral_supSeq μ hm, layerIntegral_supSeq μ hg, ENNReal.add_iSup]
    exact iSup_congr ih

/-- Additivity also holds after restricting to any open region. -/
theorem layerValuation_add (f g : LowerFunction X) (U : X) :
    layerValuation μ (f + g) U = layerValuation μ f U + layerValuation μ g U :=
  layerIntegral_add (μ.restrict U) f g

/-- The horizontal integral as an additive map. -/
def layerIntegralHom : LowerFunction X →+ ℝ≥0∞ where
  toFun := layerIntegral μ
  map_zero' := layerIntegral_zero μ
  map_add' := layerIntegral_add μ

@[simp] theorem layerIntegralHom_apply (f : LowerFunction X) :
    layerIntegralHom μ f = layerIntegral μ f := rfl

theorem layerIntegral_sum {ι : Type*} (s : Finset ι) (f : ι → LowerFunction X) :
    layerIntegral μ (∑ i ∈ s, f i) = ∑ i ∈ s, layerIntegral μ (f i) :=
  map_sum (layerIntegralHom μ) f s

/-- Integrate a countable sum, expressed as the supremum of its partial sums. -/
theorem layerIntegral_supSeq_sum (f : ℕ → LowerFunction X) :
    layerIntegral μ (supSeq fun n => ∑ i ∈ Finset.range n, f i) =
      ∑' i, layerIntegral μ (f i) := by
  have hm : Monotone (fun n => ∑ i ∈ Finset.range n, f i) := by
    apply monotone_nat_of_le_succ
    intro n
    rw [Finset.sum_range_succ]
    exact le_add_self _ _
  rw [layerIntegral_supSeq μ hm, ENNReal.tsum_eq_iSup_nat]
  exact iSup_congr fun n => layerIntegral_sum μ (Finset.range n) f

/-- Open steps determine every additive integral preserving increasing limits. -/
theorem layerIntegral_unique (I : LowerFunction X →+ ℝ≥0∞)
    (hs : ∀ (c : ℚ) (U : X), 0 ≤ c → I (step c U) = ENNReal.ofReal (c : ℝ) * μ U)
    (hl : ∀ g : ℕ → LowerFunction X, Monotone g → I (supSeq g) = ⨆ n, I (g n)) :
    I = layerIntegralHom μ := by
  apply DFunLike.ext
  intro f
  change I f = layerIntegral μ f
  induction f using LowerFunction.induction_on with
  | zero => simp
  | add_step g c U hc ih => rw [map_add, ih, hs c U hc, layerIntegral_add_step μ _ hc]
  | limit g hg ih =>
    rw [hl g hg, layerIntegral_supSeq μ hg]
    exact iSup_congr ih

end
end LocaleLean.Integration
