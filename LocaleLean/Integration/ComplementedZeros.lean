/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.CoframeLifting

/-! # Recognizing complemented regions by Boolean zeros

A faithful finite law suffices to distinguish all complemented
regions by the probabilities on the original logic. No extension
of that law to a σ-valuation on regions is required.
-/

open scoped ENNReal
open SigmaValuation SigmaCompleteLattice NullMixtures
noncomputable section

namespace SigmaValuation.FiniteLaw
variable {X : Type*} [SigmaFrame X] (μ : FiniteLaw X) {A B : SigmaSublocale X}

theorem zero_compl (k : IsCompl A B) : μ.price A = 0 ↔ μ.carrier ≤ B := by
  have t := μ.price_disjoint k.disjoint
  rw [k.sup_eq_top,price_top] at t
  rw [← full_iff]
  constructor
  · intro z
    rw [z,zero_add] at t
    exact t.symm
  intro f
  exact (ENNReal.add_left_inj (μ.price_ne_top B)).mp (t.symm.trans
    (by rw [zero_add,f]))

theorem carrier_of_complemented (faith : Random.IsFaithful μ.val) (c : IsComplemented A) :
    (μ.part A).carrier = A := by
  obtain ⟨B,k⟩ := c
  have e := μ.part_modular A B
  rw [k.inf_eq_bot,k.sup_eq_top,part_bot,part_top,zero_add] at e
  have t := (carrier_add (μ.part A) (μ.part B)).symm.trans
    ((congrArg carrier e).trans (μ.carrier_top.mpr faith))
  exact le_antisymm (part_carrier _ _) (k.left_le_iff.mpr
    (codisjoint_iff.mpr (by
      exact top_unique (t.ge.trans (sup_le_sup_left (part_carrier _ _) _)))))

end SigmaValuation.FiniteLaw

namespace ProbabilityLaw
open SigmaValuation.FiniteLaw
variable {X : Type*} [SigmaFrame X] {A B : SigmaSublocale X}
  (μ : SigmaValuation X) [μ.IsFiniteValuation] (faith : Random.IsFaithful μ)

theorem probability_carrier (ν : FiniteLaw X) (t : ν ⊤ ≠ 0) :
    ∃ p : ProbabilityLaw X, p.finite.carrier = ν.carrier := by
  have b := ENNReal.inv_ne_top.mpr t
  let p : ProbabilityLaw X := ⟨(ν.scale _ b).val,⟨ENNReal.inv_mul_cancel t (ν.ne_top _)⟩⟩
  refine ⟨p,le_antisymm (ν.carrier_scale_le b) ?_⟩
  exact (congrArg carrier (ν.unscale b (ENNReal.inv_ne_zero.mpr (ν.ne_top _)))).ge.trans
    (carrier_scale_le _ _)

include faith

theorem complemented_carrier (c : IsComplemented A) (n : A ≠ ⊥) :
    ∃ p : ProbabilityLaw X, p.finite.carrier = A := by
  let ν : FiniteLaw X := ⟨μ,inferInstance⟩
  have e := ν.carrier_of_complemented faith c
  have t : ν.part A ⊤ ≠ 0 := by
    intro z
    rw [eq_zero_of_top z] at e
    apply n
    rw [← e]
    exact bot_unique (carrier_le.mpr fun a b _ => rfl)
  obtain ⟨p,k⟩ := probability_carrier _ t
  exact ⟨p,k.trans e⟩

theorem complemented_le (c : IsComplemented A) (d : IsComplemented B) :
    A ≤ B ↔ ∀ p : ProbabilityLaw X, p.finite.price B = 0 → p.finite.price A = 0 := by
  refine ⟨fun l p z => bot_unique ((p.finite.price_mono l).trans z.le),fun u => ?_⟩
  obtain ⟨C,k⟩ := d
  obtain ⟨D,l⟩ := c
  apply k.le_left_iff.mpr
  by_cases n : C = ⊥
  · rw [n]; exact disjoint_bot_right
  obtain ⟨p,e⟩ := complemented_carrier μ faith ⟨_,k.symm⟩ n
  have h := (p.finite.zero_compl l).mp (u p ((p.finite.zero_compl k).mpr e.le))
  exact l.disjoint.mono_right (e.ge.trans h)

theorem complemented_eq (c : IsComplemented A) (d : IsComplemented B)
    (k : ∀ p : ProbabilityLaw X, p.finite.price A = 0 ↔ p.finite.price B = 0) : A = B :=
  le_antisymm ((complemented_le μ faith c d).mpr fun p => (k p).mpr)
    ((complemented_le μ faith d c).mpr fun p => (k p).mp)

end ProbabilityLaw
end
