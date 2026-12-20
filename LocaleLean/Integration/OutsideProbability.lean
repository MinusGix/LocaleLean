/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.PriceReference
import LocaleLean.Integration.FiniteIncrement
import LocaleLean.Integration.ObservablePrices

/-! # The price increment above a region

No complement of the region is required. The increment, normalized
to a probability, detects all complemented regions it contains when
the reference is faithful in a fitted presentation.
-/

open scoped ENNReal
open SigmaCompleteLattice Order
noncomputable section
namespace SigmaValuation
variable {L : Type*} [Order.Coframe L] {P : Set L} {A B : L}

section
variable (p : SigmaValuation L) [p.IsFiniteValuation]

/-- Charge only the increase above A. -/
def abovePrice (A : L) : SigmaValuation L :=
  p.increment A (p.measure_ne_top A) (sup_inf_left A)

theorem abovePrice_apply (A B : L) : p.abovePrice A B = p (A ⊔ B) - p A := rfl

instance (A : L) : (p.abovePrice A).IsFiniteValuation :=
  ⟨ne_top_of_le_ne_top (p.measure_ne_top _) tsub_le_self⟩

theorem abovePrice_zero : p.abovePrice A B = 0 ↔ p (A ⊔ B) = p A := by
  rw [abovePrice_apply,tsub_eq_zero_iff_le]
  exact ⟨fun l => le_antisymm l (p.mono le_sup_left),Eq.le⟩

theorem abovePrice_add (A B : L) : p.abovePrice A B + p (B ⊓ A) = p B := by
  rw [inf_comm]
  exact p.increment_add A (p.measure_ne_top A) (sup_inf_left A) B

theorem abovePrice_cut (k : IsCompl A B) : p.abovePrice A = p.cut k.symm := by
  apply SigmaValuation.ext
  intro x
  apply (ENNReal.add_left_inj (p.measure_ne_top (x ⊓ A))).mp
  exact (p.abovePrice_add _ _).trans (p.cut_add k.symm x).symm

end
section
variable {L : Type*} [SigmaCompleteLattice L] {A : L} (p : SigmaValuation L) [p.IsFiniteValuation]

def normalize : SigmaValuation L := p.times (p ⊤)⁻¹

theorem normalize_zero : p.normalize A = 0 ↔ p A = 0 := by
  rw [normalize,times_apply,mul_eq_zero]
  exact or_iff_right (ENNReal.inv_ne_zero.mpr (p.measure_ne_top _))

theorem normalize_probability (h : p ⊤ ≠ 0) : p.normalize.IsProbabilityValuation :=
  ⟨ENNReal.inv_mul_cancel h (p.measure_ne_top _)⟩

end

variable {X : Type*} [SigmaFrame X] (μ : SigmaValuation X) [μ.IsFiniteValuation]
  (fit : SigmaSublocale.IsFitted X) (faith : Random.IsFaithful μ)
  {Z C : SigmaSublocale X}

instance outer_finite : (μ.outerSubValuation fit).IsFiniteValuation :=
  ⟨μ.outerSub_top.trans_ne (μ.measure_ne_top _)⟩

def offRegion (Z : SigmaSublocale X) := ((μ.outerSubValuation fit).abovePrice Z).normalize

theorem offRegion_zero : μ.offRegion fit Z C = 0 ↔ μ.outerSub (Z ⊔ C) = μ.outerSub Z :=
  (normalize_zero _).trans (abovePrice_zero _)

theorem offRegion_self (Z : SigmaSublocale X) : μ.offRegion fit Z Z = 0 :=
  (μ.offRegion_zero fit).mpr (by rw [sup_idem])

include faith

theorem offRegion_probability (h : Z ≠ ⊤) : (μ.offRegion fit Z).IsProbabilityValuation := by
  apply normalize_probability
  intro k
  have e : μ.outerSub (Z ⊔ ⊤) = μ.outerSub Z := (abovePrice_zero _).mp k
  exact h (top_unique ((μ.outer_eq_iff_complemented fit faith le_sup_left).mp e _
    ⟨⊥,isCompl_top_bot⟩ le_sup_right))

theorem offRegion_complemented (c : IsComplemented C) :
    μ.offRegion fit Z C = 0 ↔ C ≤ Z := by
  rw [offRegion_zero]
  exact ⟨fun e => (μ.outer_eq_iff_complemented fit faith le_sup_left).mp e _ c le_sup_right,
    fun l => by rw [sup_eq_left.mpr l]⟩

end SigmaValuation
end
