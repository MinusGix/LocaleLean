/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.ExtensionProduct
import LocaleLean.Integration.ExtensionCone

/-! # Countable joins of carriers

A countable family of finite laws admits a single finite law on the
same σ-frame identifying precisely the pairs identified by every law
in the list. Its carrier is the join of their carriers. No compatibility,
fittedness, or countable basis is required.
-/

open scoped ENNReal
open SigmaCompleteLattice
noncomputable section
namespace SigmaValuation.FiniteLaw
open SigmaSublocale (openSub closedSub Constructible)
variable {X : Type*} [SigmaFrame X]

variable (θ : ℕ → FiniteLaw X)

def weight (i : ℕ) := (2⁻¹ : ℝ≥0∞) ^ i / (1 + θ i ⊤)

theorem weight_pos (i) : weight θ i ≠ 0 :=
  (ENNReal.div_pos (pow_ne_zero _ (by simp))
    (ENNReal.add_ne_top.mpr ⟨ENNReal.one_ne_top,(θ i).ne_top _⟩)).ne'

theorem weight_fin (i) : weight θ i ≠ ∞ :=
  ne_top_of_le_ne_top (b := (2⁻¹ : ℝ≥0∞) ^ i) (by simp)
    ((ENNReal.div_le_div_left le_self_add _).trans_eq (div_one _))

def combine : FiniteLaw X where
  val := series fun i => ((θ i).scale _ (weight_fin θ i)).val
  finite := by
    constructor
    change ∑' i, weight θ i * θ i ⊤ ≠ ∞
    refine ne_top_of_le_ne_top (b := (2 : ℝ≥0∞)) (by simp) ?_
    rw [← ENNReal.tsum_geometric_two]
    exact tsum_le_tsum fun i => (mul_le_mul_right (le_add_self (a := θ i ⊤)
      (b := 1)) (weight θ i)).trans (by rw [mul_comm]; exact ENNReal.mul_div_le)

theorem combine_apply (a : X) : combine θ a = ∑' i, weight θ i * θ i a := rfl

theorem combine_eq {a b : X} (l : a ≤ b) :
    combine θ a = combine θ b ↔ ∀ i, θ i a = θ i b := by
  refine ⟨fun e i => ?_,fun h => tsum_congr fun i => congrArg (weight θ i * ·) (h i)⟩
  by_contra bad
  have lt := lt_of_le_of_ne ((θ i).mono l) bad
  have k (j) : weight θ j * θ j a ≤ weight θ j * θ j b :=
    mul_le_mul_right ((θ j).mono l) _
  have p : weight θ i * θ i a < weight θ i * θ i b := by
    rw [mul_comm,mul_comm (weight θ i)]
    exact ENNReal.mul_lt_mul_left (weight_pos θ i) (weight_fin θ i) lt
  exact (ENNReal.tsum_lt_tsum ((combine θ).ne_top a) k p).ne e

theorem carrier_combine : (combine θ).carrier = ⨆ i, (θ i).carrier := by
  refine le_antisymm (carrier_le.mpr fun a b h => ?_) (iSup_le fun i a b h => ?_)
  · exact tsum_congr fun i => congrArg (weight θ i * ·) (carrier_le.mp
      (iSup_le_iff.mp (le_refl (⨆ j, (θ j).carrier)) i) a b h)
  obtain ⟨p,q⟩ := ((combine θ).carrier_rel _ _).mp h
  exact ((θ i).carrier_rel _ _).mpr
    ⟨((combine_eq θ inf_le_left).mp p.symm i).symm,
      ((combine_eq θ inf_le_right).mp q.symm i).symm⟩

theorem generated_carriers : Order.GeneratedByCountableSubcovers
    (SigmaSublocale (⨆ i, (θ i).carrier).Quotient) := by
  rw [← carrier_combine]
  exact (LocaleLean.Integration.Conditioning.Reduction.faithful (combine θ).val).generated

end SigmaValuation.FiniteLaw
end
