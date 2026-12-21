/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.BooleanDefect

/-! # The cone of cocontinuously extendible finite laws

The obstruction formula makes extension hereditary for the increment
order. Positive mixtures cannot conceal a failing component.
-/

open scoped ENNReal
open SigmaCompleteLattice
noncomputable section
namespace SigmaValuation.FiniteLaw
open SigmaSublocale (openSub closedSub Constructible)
variable {X : Type*} [SigmaFrame X]

variable {μ ν : FiniteLaw X}

theorem boolean_add_iff (μ ν : FiniteLaw X) :
    (μ + ν).BooleanContinuity ↔ μ.BooleanContinuity ∧ ν.BooleanContinuity := by
  simp only [boolean_iff_overlap,price_add,add_eq_zero]
  exact ⟨fun h => ⟨fun c d m t e => (h c d m t e).1,fun c d m t e => (h c d m t e).2⟩,
    fun ⟨a,b⟩ c d m t e => ⟨a c d m t e,b c d m t e⟩⟩

theorem BooleanContinuity.down (h : ν.BooleanContinuity) (l : μ ≤ ν) :
    μ.BooleanContinuity := by
  obtain ⟨γ,rfl⟩ := le_iff_exists.mp l
  exact ((boolean_add_iff _ _).mp h).1

def scale (μ : FiniteLaw X) (r : ℝ≥0∞) (fin : r ≠ ∞) : FiniteLaw X where
  val := {
    toFun u := r * μ u
    map_bot' := by simp
    monotone' := fun _ _ l => mul_le_mul_right (μ.mono l) _
    modular' := by intro a b; rw [← mul_add,← mul_add,μ.val.modular]
    σcontinuous' := by intro f h; rw [μ.val.σcontinuous h,ENNReal.mul_iSup] }
  finite := ⟨ENNReal.mul_ne_top fin (μ.ne_top _)⟩

@[simp] theorem scale_apply (μ : FiniteLaw X) {r : ℝ≥0∞} (fin : r ≠ ∞) (u : X) :
    μ.scale r fin u = r * μ u := rfl

theorem scale_mono {r : ℝ≥0∞} (fin : r ≠ ∞) (l : μ ≤ ν) :
    μ.scale r fin ≤ ν.scale r fin := by
  intro a b k
  rw [scale_apply,scale_apply,scale_apply,scale_apply,← mul_add,← mul_add]
  exact mul_le_mul_right (increment l k) _

theorem carrier_scale_le (μ : FiniteLaw X) {r : ℝ≥0∞} (fin : r ≠ ∞) :
    (μ.scale r fin).carrier ≤ μ.carrier :=
  carrier_le.mpr fun a b h => congrArg (r * ·) (carrier_le.mp le_rfl a b h)

theorem unscale (μ : FiniteLaw X) {r : ℝ≥0∞} (fin : r ≠ ∞) (pos : r ≠ 0) :
    (μ.scale r fin).scale r⁻¹ (ENNReal.inv_ne_top.mpr pos) = μ := by
  ext x
  rw [scale_apply,scale_apply,← mul_assoc,ENNReal.inv_mul_cancel pos fin,one_mul]

theorem part_scale (μ : FiniteLaw X) {r : ℝ≥0∞} (fin : r ≠ ∞) (pos : r ≠ 0)
    (A : SigmaSublocale X) : (μ.scale r fin).part A = (μ.part A).scale r fin := by
  refine le_antisymm ?_ (le_part.mpr
    ⟨scale_mono _ (part_le _ _),(carrier_scale_le _ _).trans (part_carrier _ _)⟩)
  let θ := (μ.scale r fin).part A
  have step : θ.scale r⁻¹ (ENNReal.inv_ne_top.mpr pos) ≤ μ.part A :=
    le_part.mpr ⟨(scale_mono _ (part_le _ _)).trans (μ.unscale fin pos).le,
      (carrier_scale_le _ _).trans (part_carrier _ _)⟩
  have back := scale_mono fin step
  have eq : (θ.scale r⁻¹ (ENNReal.inv_ne_top.mpr pos)).scale r fin = θ := by
    ext x
    rw [scale_apply,scale_apply,← mul_assoc,ENNReal.mul_inv_cancel pos fin,one_mul]
  exact eq.ge.trans back

theorem price_scale (μ : FiniteLaw X) {r : ℝ≥0∞} (fin : r ≠ ∞) (pos : r ≠ 0)
    (A : SigmaSublocale X) : (μ.scale r fin).price A = r * μ.price A := by
  rw [price,part_scale μ fin pos,scale_apply]
  rfl

theorem boolean_scale_iff (μ : FiniteLaw X) {r : ℝ≥0∞} (fin : r ≠ ∞) (pos : r ≠ 0) :
    (μ.scale r fin).BooleanContinuity ↔ μ.BooleanContinuity := by
  simp only [boolean_iff_overlap,price_scale μ fin pos,mul_eq_zero,pos,false_or]

/-- Add a new law with relative weight r, then normalize. -/
def blend (μ ν : FiniteLaw X) (r : ℝ≥0∞) (fin : r ≠ ∞) : FiniteLaw X :=
  (μ + ν.scale r fin).scale (1+r)⁻¹ (by simp)

theorem blend_apply (μ ν : FiniteLaw X) {r : ℝ≥0∞} (fin : r ≠ ∞) (x : X) :
    μ.blend ν r fin x = (μ x + r * ν x) / (1+r) := by
  rw [blend,scale_apply,add_apply,scale_apply,mul_comm,div_eq_mul_inv]

theorem boolean_blend_iff (μ ν : FiniteLaw X) {r : ℝ≥0∞} (fin : r ≠ ∞) (pos : r ≠ 0) :
    (μ.blend ν r fin).BooleanContinuity ↔ μ.BooleanContinuity ∧ ν.BooleanContinuity := by
  rw [blend,boolean_scale_iff _ _ (by simp [fin]),boolean_add_iff,boolean_scale_iff _ _ pos]

theorem blend_probability (μ ν : FiniteLaw X) {r : ℝ≥0∞} (fin : r ≠ ∞)
    (a : μ ⊤ = 1) (b : ν ⊤ = 1) : (μ.blend ν r fin).val.IsProbabilityValuation := by
  constructor
  rw [blend_apply,a,b,mul_one,ENNReal.div_self (by simp) (by simp [fin])]

theorem blend_faithful {r : ℝ≥0∞} (fin : r ≠ ∞) (h : Random.IsFaithful μ.val) :
    Random.IsFaithful (μ.blend ν r fin).val := by
  intro a b l e
  apply h _ _ l
  rw [blend_apply,blend_apply,ENNReal.div_eq_div_iff (by simp) (by simp [fin])
    (by simp) (by simp [fin]),ENNReal.mul_right_inj (by simp) (by simp [fin])] at e
  exact (μ.mono l).eq_or_lt.resolve_right fun t =>
    (ENNReal.add_lt_add_of_lt_of_le (ENNReal.mul_ne_top fin (ν.ne_top a)) t
      (mul_le_mul_right (ν.mono l) _)).ne e

end SigmaValuation.FiniteLaw
end
