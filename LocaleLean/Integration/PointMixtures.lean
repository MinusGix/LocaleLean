/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.SingularCarriers
import LocaleLean.Integration.PointExtension
import LocaleLean.Integration.AtomicProbability

/-! # Price and carrier of a positive mixture of point laws

The carrier is the join of the point atoms, whereas positivity on
a region is literal containment of at least one of the points.
-/

open scoped ENNReal
open SigmaCompleteLattice
noncomputable section
namespace SigmaValuation.FiniteLaw
variable {X : Type*} [SigmaFrame X]
  {μ ν ρ τ : FiniteLaw X} {A B : SigmaSublocale X}
open SigmaSublocale (kernel)

theorem point_price_one (p : Point X) : (pointLaw p).price (kernel p) = 1 :=
  (full_iff.mpr (point_carrier p).le).trans
    (IsProbabilityValuation.measure_top (μ := dirac p))

theorem point_zero (p : Point X) :
    (pointLaw p).price A = 0 ↔ ¬ kernel p ≤ A := by
  refine ⟨fun z l => one_ne_zero (bot_unique ((point_price_one p).ge.trans
    (((pointLaw p).price_mono l).trans_eq z))),fun h => ?_⟩
  have e : ((pointLaw p).part A).carrier = ⊥ :=
    (p.kernel_atom.le_iff.mp ((carrier_mono (part_le _ _)).trans_eq
      (point_carrier p))).resolve_right
      fun k => h (k.ge.trans (part_carrier _ _))
  rw [price,eq_zero_of_carrier e,zero_apply]

variable (p : ℕ → Point X)

def pointMix : FiniteLaw X := ⟨geometric (fun i => dirac (p i)),inferInstance⟩

instance : (pointMix p).val.IsProbabilityValuation := by
  unfold pointMix
  change (geometric (fun i => dirac (p i))).IsProbabilityValuation
  infer_instance

private theorem row_fin (i) : RowOpens.weight i ≠ ∞ :=
  ENNReal.mul_ne_top (by simp) (ENNReal.pow_ne_top (by simp))

private theorem row_pos (i) : RowOpens.weight i ≠ 0 := by simp [RowOpens.weight]

private def term (i : ℕ) := (pointLaw (p i)).scale (RowOpens.weight i) (row_fin i)

private theorem mixture : (pointMix p).IsSeries (term p) := fun _ => rfl

theorem pointMix_carrier : (pointMix p).carrier = ⨆ i, kernel (p i) := by
  rw [(mixture p).carrier_eq]
  exact iSup_congr fun i => ((pointLaw _).carrier_scale _ (row_pos i)).trans (point_carrier _)

theorem pointMix_null :
    (pointMix p).price A = 0 ↔ ∀ i, ¬ kernel (p i) ≤ A := by
  rw [(mixture p).null]
  apply forall_congr'
  intro i
  rw [term,price_scale _ _ (row_pos i),mul_eq_zero,or_iff_right (row_pos i),point_zero]

theorem pointMix_singular :
    (pointMix p).Singular μ ↔ ∀ i, μ.price (kernel (p i)) = 0 := by
  rw [(mixture p).singular]
  apply forall_congr'
  intro i
  have e : (term p i).carrier = kernel (p i) :=
    ((pointLaw _).carrier_scale _ (row_pos i)).trans (point_carrier _)
  rw [← e]
  refine ⟨fun h => ?_,Singular.of_carrier⟩
  by_contra k
  obtain ⟨B,z,t⟩ := h.symm.approx (show μ ⊤ - μ.price (term p i).carrier < μ ⊤ from
    ENNReal.sub_lt_self (μ.ne_top _) (fun b => k (bot_unique ((μ.price_bound _).trans_eq b))) k)
  have n : ¬ (term p i).carrier ≤ B := by
    rw [term,price_scale _ _ (row_pos i),mul_eq_zero,or_iff_right (row_pos i),
      point_zero] at z
    rwa [e]
  have d : Disjoint (term p i).carrier B := disjoint_iff.mpr
    (((e.symm ▸ (p i).kernel_atom : IsAtom (term p i).carrier).le_iff.mp inf_le_left).resolve_right
      fun w => n (w.ge.trans inf_le_right))
  have b := μ.price_bound ((term p i).carrier ⊔ B)
  rw [μ.price_disjoint d] at b
  rw [ENNReal.sub_lt_iff_lt_right (μ.price_ne_top _) (μ.price_bound _),add_comm] at t
  exact t.not_ge b

end SigmaValuation.FiniteLaw
end
