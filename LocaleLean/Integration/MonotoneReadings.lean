/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.NullSize
import Mathlib.Analysis.Real.Cardinality

/-! # Injective monotone readings on dense exceptions

There are continuum many disjoint jumps in a single chain of dense
null pieces below a common region with no nonempty Gδ subpart.
A monotone binary reading detects at most one of these jumps. An
extended nonnegative real reading detects only countably many.
Injectivity alone on these pieces therefore requires continuum many
readings, with no order reflection hypothesis.
-/

open Cardinal
open scoped ENNReal
namespace CantorSpace.NullPieces.BlockCodes
open SigmaSublocale NoAlarm
noncomputable section
local notation "X" => RandomOpens
local notation "L" => SigmaSublocale X
variable {ι : Type*}

theorem jump_chain :
    ∃ a b : ℝ → ↥Regions, (∀ r, a r < b r) ∧ (∀ r s, r < s → b r ≤ a s) ∧
      (∀ r, (b r).val ≤ universal) := by
  obtain ⟨e⟩ := Cardinal.eq.mp (mk_real.trans mk_set_nat.symm)
  refine ⟨fun r => denseEmbedding (e '' Set.Iio r),fun r => denseEmbedding (e '' Set.Iic r),
    fun r => denseEmbedding.lt_iff_lt.mpr ?_,
    fun r s l => denseEmbedding.le_iff_le.mpr (Set.image_mono (Set.Iic_subset_Iio.mpr l)),
    fun _ => encode_le _⟩
  refine lt_of_le_not_ge (Set.image_mono Set.Iio_subset_Iic_self) fun k => ?_
  obtain ⟨s,l,z⟩ := k (Set.mem_image_of_mem e (Set.mem_Iic.mpr (le_refl r)))
  exact (show s < r from l).ne (e.injective z)

/-- All the jumps are in one null interval. Only detection of strict
comparisons is assumed. -/
theorem binary_lower (p : ι → ↥Regions → Prop) (m : ∀ i, Monotone (p i))
    (d : ∀ A B : ↥Regions, A < B → B.val ≤ universal → ∃ i, p i B ∧ ¬ p i A) :
    Nonempty (ℝ ↪ ι) := by
  obtain ⟨a,b,h,k,u⟩ := jump_chain
  choose i x y using fun r => d _ _ (h r) (u r)
  have t (r s : ℝ) (l : r < s) : i r ≠ i s := by
    intro e
    exact y s (m _ (k _ _ l) (e ▸ x r))
  exact ⟨⟨i,fun r s e => le_antisymm (le_of_not_gt fun l => t s r l e.symm)
    (le_of_not_gt fun l => t r s l e)⟩⟩

theorem price_lower {κ : Type} (p : κ → ↥Regions → ℝ≥0∞) (m : ∀ i, Monotone (p i))
    (d : ∀ A B : ↥Regions, A < B → B.val ≤ universal → ∃ i, p i A < p i B) :
    𝔠 ≤ #κ := by
  let v (q : ℚ) : ℝ≥0∞ := (q : ℝ).toNNReal
  let t := fun (j : κ × ℚ) (A : ↥Regions) => v j.2 < p j.1 A
  have e : Nonempty (ℝ ↪ κ × ℚ) := by
    refine binary_lower t (fun j _ _ k l => lt_of_lt_of_le l (m _ k)) ?_
    intro A B k b
    obtain ⟨i,l⟩ := d _ _ k b
    obtain ⟨q,_,a,c⟩ := ENNReal.lt_iff_exists_rat_btwn.mp l
    exact ⟨(i,q),c,a.not_gt⟩
  obtain ⟨f⟩ := e
  have : Nonempty κ := ⟨(f 0).1⟩
  have a : 𝔠 ≤ #κ * ℵ₀ := by
    have l : #ℝ ≤ #(κ × ℚ) := ⟨f⟩
    rw [mk_real,mk_prod,lift_id,lift_id] at l
    exact l.trans (mul_le_mul' le_rfl (mk_le_aleph0_iff.mpr inferInstance))
  rw [mul_eq_max_of_aleph0_le_right (mk_ne_zero_iff.mpr inferInstance) le_rfl] at a
  exact (le_max_iff.mp a).resolve_right aleph0_lt_continuum.not_ge

end
end CantorSpace.NullPieces.BlockCodes
