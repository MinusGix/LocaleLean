/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.SectionMass

/-! # Product σ-valuations

Integrate the section mass to obtain a valuation on the tensor product.
Rectangles determine it even at infinite mass. In particular, exchanging
the factors preserves this valuation.
-/

open SigmaCompleteLattice SigmaFrame SigmaFrame.Tensor
open scoped ENNReal LocaleIntegral
noncomputable section
universe u

namespace LocaleLean.Integration.Horizontal

/-- The rectangle rule for any extended height, including ∞. -/
theorem area_rectangle_ennreal {w : ℚ → ℝ≥0∞} {z m : ℝ≥0∞}
    (hw : ∀ q, 0 ≤ q → w q = if ENNReal.ofReal (q : ℝ) < z then m else 0) :
    area w = z * m := by
  have upper {a : ℚ} {l : List ℚ} (ha : 0 ≤ a) (hl : (a :: l).Pairwise (· ≤ ·)) :
      strips w a l ≤ (z - ENNReal.ofReal (a : ℝ)) * m := by
    induction l generalizing a with
    | nil => exact bot_le
    | cons b l ih =>
      obtain ⟨h, ht⟩ := List.pairwise_cons.mp hl
      have hab := h b (by simp)
      have hb := ha.trans hab
      have hle := ENNReal.ofReal_le_ofReal (show (a : ℝ) ≤ b by exact_mod_cast hab)
      rw [strips, hw b hb]
      refine (add_le_add le_rfl (ih hb ht)).trans ?_
      split
      next e =>
        rw [ENNReal.ofReal_sub _ (by exact_mod_cast ha), ← add_mul, add_comm,
          tsub_add_tsub_cancel e.le hle]
      · rw [mul_zero, zero_add]
        exact mul_le_mul_left (tsub_le_tsub_left hle z) m
  apply le_antisymm
  · exact iSup_le fun l => by simpa using upper le_rfl l.property
  · let R := {q : ℚ // 0 ≤ q ∧ ENNReal.ofReal (q : ℝ) < z}
    have hz : z ≤ ⨆ r : R, ENNReal.ofReal (r.val : ℝ) := by
      by_contra! h
      obtain ⟨q, hq, hlo, hhi⟩ := ENNReal.lt_iff_exists_rat_btwn.mp h
      exact hlo.not_ge (le_iSup (fun r : R => ENNReal.ofReal (r.val : ℝ)) ⟨q, hq, hhi⟩)
    refine (mul_le_mul_left hz m).trans ?_
    rw [ENNReal.iSup_mul]
    apply iSup_le
    rintro ⟨q, hq, hqz⟩
    refine le_iSup_of_le (⟨[q], by simp [hq]⟩ : Levels) ?_
    simp [strips, hw q hq, hqz]

end LocaleLean.Integration.Horizontal

namespace SigmaValuation
open LocaleLean.Integration

variable {X Y : Type u} [SigmaFrame X] [SigmaFrame Y]

/-- Push a valuation forward along a locale map given by inverse image h. -/
def map (μ : SigmaValuation X) (h : Y →σ X) : SigmaValuation Y where
  toFun U := μ (h U)
  map_bot' := by rw [h.map_bot, μ.map_bot]
  monotone' := μ.mono.comp h.monotone
  modular' U V := by rw [h.map_sup, h.map_inf, μ.modular]
  σcontinuous' f hf := by rw [h.map_σSup]; exact μ.σcontinuous (h.monotone.comp hf)

@[simp] theorem map_apply (μ : SigmaValuation X) (h : Y →σ X) (U : Y) :
    μ.map h U = μ (h U) := rfl

private theorem agree_sup {μ ν : SigmaValuation X} {U V : X}
    (hu : μ U = ν U) (hv : μ V = ν V) (hi : μ (U ⊓ V) = ν (U ⊓ V)) :
    μ (U ⊔ V) = ν (U ⊔ V) := by
  by_cases e : μ (U ⊓ V) = ⊤
  · have h : U ⊓ V ≤ U ⊔ V := inf_le_left.trans le_sup_left
    exact (top_unique (e.ge.trans (μ.mono h))).trans
      (top_unique ((hi.symm.trans e).ge.trans (ν.mono h))).symm
  apply (ENNReal.add_left_inj e).mp
  rw [← μ.modular, hi, ← ν.modular, hu, hv]

variable [DecidableEq X] [DecidableEq Y]

/-- Valuations on a σ-frame tensor are determined by their rectangle values.
The induction keeps track of intersections with a further rectangle. -/
theorem tensor_ext {μ ν : SigmaValuation (X ⊗σ Y)}
    (h : ∀ a b, μ (tmul a b) = ν (tmul a b)) : μ = ν := by
  apply ext
  intro W
  obtain ⟨a, b, rfl⟩ := exists_rectangles W
  let s := fun i => tmul (a i) (b i)
  have aux (n : ℕ) (x : X) (y : Y) :
      μ (partialSup s n ⊓ tmul x y) = ν (partialSup s n ⊓ tmul x y) := by
    induction n generalizing x y with
    | zero => rw [partialSup_zero, bot_inf_eq, μ.map_bot, ν.map_bot]
    | succ n ih =>
      rw [partialSup_succ, inf_comm, SigmaFrame.inf_sup_left, inf_comm (tmul x y) (s n),
        inf_comm (tmul x y) (partialSup s n)]
      change μ ((tmul (a n) (b n) ⊓ tmul x y) ⊔ _) = ν ((tmul (a n) (b n) ⊓ tmul x y) ⊔ _)
      rw [tmul_inf_tmul]
      apply agree_sup (h _ _) (ih x y)
      rw [inf_comm, inf_assoc, tmul_inf_tmul]
      exact ih _ _
  rw [σSup_eq_σSup_partialSup s, μ.σcontinuous (partialSup_mono s),
    ν.σcontinuous (partialSup_mono s)]
  exact iSup_congr fun i => by simpa only [tmul_top, inf_top_eq] using aux i ⊤ ⊤

variable (μ : SigmaValuation X) (ν : SigmaValuation Y)

/-- The product on opens, computed by taking the Y-section first. -/
def prod : SigmaValuation (X ⊗σ Y) where
  toFun W := ∫ₗ sectionMass ν W ∂μ
  map_bot' := by rw [sectionMass_bot, layerIntegral_zero]
  monotone' := (layerIntegral_mono μ).comp (sectionMass_mono ν)
  modular' V W := by rw [← layerIntegral_add, ← layerIntegral_add, sectionMass_modular]
  σcontinuous' W hw := by
    rw [sectionMass_σSup ν hw]
    exact layerIntegral_supSeq μ ((sectionMass_mono ν).comp hw)

theorem prod_apply (W : X ⊗σ Y) : μ.prod ν W = ∫ₗ sectionMass ν W ∂μ := rfl

@[simp] theorem prod_tmul (a : X) (b : Y) : μ.prod ν (tmul a b) = μ a * ν b := by
  rw [mul_comm]
  apply Horizontal.area_rectangle_ennreal
  intro q hq
  rw [sectionMass_tmul_above ν _ _ hq]
  split <;> simp

@[simp] theorem prod_top : μ.prod ν ⊤ = μ ⊤ * ν ⊤ := by
  simpa only [tmul_top] using μ.prod_tmul ν ⊤ ⊤

instance [IsFiniteValuation μ] [IsFiniteValuation ν] : IsFiniteValuation (μ.prod ν) :=
  ⟨by rw [prod_top]; exact ENNReal.mul_ne_top (μ.measure_ne_top _) (ν.measure_ne_top _)⟩

instance [IsProbabilityValuation μ] [IsProbabilityValuation ν] :
    IsProbabilityValuation (μ.prod ν) :=
  ⟨by rw [prod_top, IsProbabilityValuation.measure_top,
    IsProbabilityValuation.measure_top, one_mul]⟩

theorem prod_unique {ρ : SigmaValuation (X ⊗σ Y)}
    (h : ∀ a b, ρ (tmul a b) = μ a * ν b) : ρ = μ.prod ν :=
  tensor_ext fun a b => (h a b).trans (μ.prod_tmul ν a b).symm

@[simp] theorem prod_swap (W : X ⊗σ Y) : ν.prod μ (swap W) = μ.prod ν W := by
  have e : (ν.prod μ).map swap = μ.prod ν := by
    apply prod_unique
    intro a b
    rw [map_apply, swap_tmul, prod_tmul, mul_comm]
  exact DFunLike.congr_fun e W

end SigmaValuation

scoped[LocaleIntegral] infixr:70 " ⊗ᵥ " => SigmaValuation.prod

namespace LocaleLean.Integration
open LowerFunction SigmaValuation
variable {X Y : Type u} [SigmaFrame X] [SigmaFrame Y]

/-- A constant factor in the masses of all opens pulls out of the integral. -/
theorem layerIntegral_pullback_scale (μ : SigmaValuation X) (ν : SigmaValuation Y) (h : X →σ Y)
    (c : ℝ≥0∞) (hm : ∀ a, ν (h a) = μ a * c) (f : 𝓛₊ X) :
    (∫ₗ f.pullback h ∂ν) = (∫ₗ f ∂μ) * c := by
  induction f using LowerFunction.induction_on with
  | zero => simp
  | add_step g d U hd ih =>
    have e : (step d U).pullback h = step d (h U) := by
      ext q
      rw [pullback_above, step_above, step_above]
      split_ifs <;> simp
    rw [pullback_add, e, layerIntegral_add, ih, layerIntegral_step, hm, layerIntegral_add,
      layerIntegral_step, add_mul, mul_assoc]
  | limit g hg ih =>
    have hu : Monotone fun n => (g n).pullback h := fun _ _ k q => h.monotone (hg k q)
    rw [pullback_supSeq, layerIntegral_supSeq ν hu, layerIntegral_supSeq μ hg, ENNReal.iSup_mul]
    exact iSup_congr ih

variable [DecidableEq X] [DecidableEq Y] (μ : SigmaValuation X) (ν : SigmaValuation Y)

/-- Independent changes of density commute with taking products. -/
theorem layerValuation_prod (f : 𝓛₊ X) (g : 𝓛₊ Y) :
    (f.pullback inl * g.pullback inr) •ₗ (μ ⊗ᵥ ν) = (f •ₗ μ) ⊗ᵥ (g •ₗ ν) := by
  have e : f.pullback inl •ₗ (μ ⊗ᵥ ν) = (f •ₗ μ) ⊗ᵥ ν := by
    apply prod_unique
    intro a b
    rw [layerValuation_apply, layerValuation_apply]
    apply layerIntegral_pullback_scale
    intro x
    rw [restrict_apply, restrict_apply, ← prod_tmul]
    congr 1
    rw [tmul_def, tmul_def, SigmaFrameHom.map_inf, inf_right_comm]
  rw [← layerValuation_density, e]
  apply prod_unique
  intro a b
  rw [layerValuation_apply, mul_comm, layerValuation_apply ν]
  apply layerIntegral_pullback_scale
  intro y
  rw [restrict_apply, restrict_apply, mul_comm, ← prod_tmul]
  congr 1
  rw [tmul_def, tmul_def, SigmaFrameHom.map_inf, inf_assoc]

/-- The integral of a product of separate payoffs factors, even for 0 times ∞. -/
theorem layerIntegral_prod (f : 𝓛₊ X) (g : 𝓛₊ Y) :
    (∫ₗ f.pullback inl * g.pullback inr ∂(μ ⊗ᵥ ν)) = (∫ₗ f ∂μ) * (∫ₗ g ∂ν) := by
  rw [← layerValuation_top, layerValuation_prod, prod_top, layerValuation_top, layerValuation_top]

end LocaleLean.Integration
end
