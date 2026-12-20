/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.RationalRays
import LocaleLean.Integration.FiniteReduction
import LocaleLean.Integration.PointExtension

/-! # Changing one observable price destroys extendibility

A countably based logic admits two faithful probabilities, agreeing
except at a single open. All ordinary outer prices agree to an
arbitrarily small multiplicative factor. Exactly one of the two
probabilities has an extension to the region lattice.
-/

open scoped ENNReal
open SigmaValuation SigmaCompleteLattice
namespace RationalRays
noncomputable section
open SigmaSublocale (openSub kernel)
open SigmaValuation.FiniteLaw

def base : FiniteLaw Opens := ⟨atomic.onOpens,inferInstance⟩

theorem base_top : base ⊤ = 1 := IsProbabilityValuation.measure_top (μ := atomic.onOpens)

theorem base_continuous : base.BooleanContinuity :=
  (faithful_iff_extension (μ := base) strict).mpr ⟨atomic,rfl⟩

theorem cut_fails : ¬ (pointLaw cut).BooleanContinuity := by
  intro h
  have c := (point_extension_iff cut basis).mp ⟨_,h.on_opens⟩
  obtain ⟨Z,e⟩ := c
  have full : Z = ⊤ := top_unique (rare_cut Z e.sup_eq_top.ge)
  exact cut.kernel_ne_bot (by simpa only [full,inf_top_eq] using e.inf_eq_bot)

def original := base.blend (pointLaw (atRat 0)) 1 ENNReal.one_ne_top
def shifted := base.blend (pointLaw cut) 1 ENNReal.one_ne_top

theorem original_strict : Random.IsFaithful original.val :=
  blend_faithful (μ := base) _ strict

theorem original_continuous : original.BooleanContinuity :=
  (base.boolean_blend_iff _ _ one_ne_zero).mpr
    ⟨base_continuous,boolean_of_point_complement _ (complemented 0)⟩

theorem shifted_fails : ¬ shifted.BooleanContinuity :=
  fun h => cut_fails ((base.boolean_blend_iff _ _ one_ne_zero).mp h).2

instance : original.val.IsProbabilityValuation :=
  base.blend_probability _ _ base_top (IsProbabilityValuation.measure_top (μ := dirac _))

instance : shifted.val.IsProbabilityValuation :=
  base.blend_probability _ _ base_top (IsProbabilityValuation.measure_top (μ := dirac _))

theorem cut_le (u : Opens) : cut u → atRat 0 u := by
  intro h
  exact LowerSet.Iic_le.mp ((le_total u (LowerSet.Iic 0)).resolve_left h)

theorem cut_eq {u : Opens} (ne : u ≠ LowerSet.Iic 0) : cut u ↔ atRat 0 u :=
  ⟨cut_le _,fun h l => ne (le_antisymm l (LowerSet.Iic_le.mpr h))⟩

theorem shifted_le (u : Opens) : shifted u ≤ original u := by
  have h : pointLaw cut u ≤ pointLaw (atRat 0) u := by
    change dirac cut u ≤ dirac (atRat 0) u
    by_cases a : cut u
    · simp [a,cut_le _ a]
    simp [a]
  rw [shifted,original,blend_apply,blend_apply,one_mul,one_mul,div_eq_mul_inv,div_eq_mul_inv]
  exact mul_le_mul_left (add_le_add_right h _) _

theorem shifted_eq {u : Opens} (ne : u ≠ LowerSet.Iic 0) : shifted u = original u := by
  have h : pointLaw cut u = pointLaw (atRat 0) u := by
    change dirac cut u = dirac (atRat 0) u
    classical
    rw [dirac_apply,dirac_apply]
    exact if_congr (cut_eq ne) rfl rfl
  rw [shifted,original,blend_apply,blend_apply,h]

variable {r : ℝ≥0∞} (fin : r ≠ ∞)

def perturbed := original.blend shifted r fin

theorem strict_perturbed : Random.IsFaithful (perturbed fin).val :=
  blend_faithful _ original_strict

instance : (perturbed fin).val.IsProbabilityValuation :=
  original.blend_probability _ _ (IsProbabilityValuation.measure_top (μ := original.val))
    (IsProbabilityValuation.measure_top (μ := shifted.val))

theorem no_extension (pos : r ≠ 0) :
    ¬ ∃ ρ : SigmaValuation Region, ρ.onOpens = (perturbed fin).val := by
  rw [← faithful_iff_extension (strict_perturbed fin)]
  exact fun h => shifted_fails ((original.boolean_blend_iff _ fin pos).mp h).2

theorem same_elsewhere {u : Opens} (ne : u ≠ LowerSet.Iic 0) :
    perturbed fin u = original u := by
  rw [perturbed,blend_apply,shifted_eq ne,div_eq_mul_inv,mul_comm _ (1+r)⁻¹]
  rw [show original u + r * original u = (1+r) * original u by rw [add_mul,one_mul],
    ← mul_assoc,ENNReal.inv_mul_cancel (by simp) (by simp [fin]),one_mul]

theorem changes_price (pos : r ≠ 0) :
    perturbed fin (LowerSet.Iic 0) ≠ original (LowerSet.Iic 0) := by
  intro e
  apply no_extension fin pos
  refine ⟨_,original_continuous.on_opens.trans (SigmaValuation.ext fun u => ?_)⟩
  by_cases eq : u = LowerSet.Iic 0
  · exact eq.symm ▸ e.symm
  exact (same_elsewhere fin eq).symm

theorem near (u : Opens) :
    original u / (1+r) ≤ perturbed fin u ∧ perturbed fin u ≤ original u := by
  rw [perturbed,blend_apply]
  constructor
  · rw [div_eq_mul_inv,div_eq_mul_inv]
    exact mul_le_mul_left le_self_add _
  apply (ENNReal.div_le_iff (by simp) (by simp [fin])).mpr
  rw [mul_add,mul_one,mul_comm (original u) r]
  exact add_le_add_right (mul_le_mul_right (shifted_le _) _) _

theorem outer_near (Z : Region) :
    original.val.outerSub Z / (1+r) ≤ (perturbed fin).val.outerSub Z ∧
      (perturbed fin).val.outerSub Z ≤ original.val.outerSub Z := by
  constructor
  · apply outerSub_div_le_of_le_mul
    intro u
    rw [mul_comm]
    exact (ENNReal.div_le_iff (by simp) (by simp [fin])).mp (near fin u).1
  exact le_iInf₂ fun u h =>
    ((perturbed fin).val.outerSub_le_of_le h).trans (near fin u).2

theorem same_nulls : (perturbed fin).val.nullPieces = original.val.nullPieces := by
  ext Z
  obtain ⟨a,b⟩ := outer_near fin Z
  change (perturbed fin).val.outerSub Z = 0 ↔ original.val.outerSub Z = 0
  exact ⟨fun e => (ENNReal.div_eq_zero_iff.mp (bot_unique (a.trans e.le))).resolve_right
    (by simp [fin]),fun e => bot_unique (b.trans e.le)⟩

end
end RationalRays
