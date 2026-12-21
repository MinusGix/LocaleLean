/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.Doubled
import LocaleLean.Integration.RegionNulls
import LocaleLean.Integration.WideExtensions

/-! # Keeping the open prices and all zero regions fixed

Whenever the canonical extension exists, taking midpoints with it
embeds the entire family of extensions into those that agree with
it on all null regions. This family can contain a noncocontinuous law.
-/

open scoped ENNReal
namespace SigmaValuation
noncomputable section

section Lattice
variable {L : Type*} [SigmaCompleteLattice L] (ρ τ σ : SigmaValuation L)

theorem midpoint_value (A : L) : ρ.midpoint τ A = (ρ A + τ A) * 2⁻¹ := rfl

theorem midpoint_self : ρ.midpoint ρ = ρ := by
  apply SigmaValuation.ext
  intro A
  rw [midpoint_value,← mul_two,mul_assoc,ENNReal.mul_inv_cancel (by norm_num) (by norm_num),
    mul_one]

theorem midpoint_order [ρ.IsFiniteValuation] (A : L) :
    ρ.midpoint τ A ≤ ρ.midpoint σ A ↔ τ A ≤ σ A := by
  rw [midpoint_value,midpoint_value,
    ENNReal.mul_le_mul_iff_left (by norm_num) (by norm_num),
    ENNReal.add_le_add_iff_left (ρ.measure_ne_top A)]

end Lattice

open FiniteLaw
variable {X : Type*} [SigmaFrame X] {ρ τ σ : SigmaValuation (SigmaSublocale X)}

theorem midpoint_opens (e : τ.onOpens = ρ.onOpens) :
    (ρ.midpoint τ).onOpens = ρ.onOpens := by
  change ρ.onOpens.midpoint τ.onOpens = _
  rw [e,midpoint_self]

theorem midpoint_zeros [ρ.IsFiniteValuation] (h : ρ.IsCocontinuous)
    (e : τ.onOpens = ρ.onOpens) : (ρ.midpoint τ).zeros = ρ.zeros := by
  have := finite_of_agree (μ := ρ.openLaw) e
  ext A
  have l : τ A ≤ ρ A := (extension_le (μ := ρ.openLaw) e A).trans
    ((cocontinuous_iff (μ := ρ.openLaw) rfl).mp h A).ge
  change ρ.midpoint τ A = 0 ↔ ρ A = 0
  have t := midpoint_eq_iff ρ τ (bot_le : ⊥ ≤ A)
  rw [map_bot,map_bot,map_bot] at t
  exact ⟨fun z => ((t.mp z.symm).1).symm,
    fun a => (t.mpr ⟨a.symm,(bot_unique (l.trans a.le)).symm⟩).symm⟩

theorem midpoint_cocontinuous [ρ.IsFiniteValuation] (h : ρ.IsCocontinuous)
    (e : τ.onOpens = ρ.onOpens) : (ρ.midpoint τ).IsCocontinuous ↔ τ.IsCocontinuous := by
  have := finite_of_agree (μ := ρ.openLaw) e
  constructor
  · intro c
    have := finite_of_agree (μ := ρ.openLaw) (midpoint_opens e)
    have m := c.open_ext h (midpoint_opens e)
    suffices τ = ρ by rw [this]; exact h
    apply SigmaValuation.ext
    intro A
    exact le_antisymm ((midpoint_order ρ τ ρ A).mp (by rw [m,midpoint_self]))
      ((midpoint_order ρ ρ τ A).mp (by rw [m,midpoint_self]))
  intro k
  rw [k.open_ext h e,midpoint_self]
  exact h

end
end SigmaValuation

namespace LocaleLean.Integration.WideCube
open SigmaSublocale SigmaCompleteLattice SigmaValuation
open scoped ENNReal
noncomputable section

theorem same_zeros_different_continuity :
    ∃ ν ρ : SigmaValuation Region,
      ν.IsProbabilityValuation ∧ ρ.IsProbabilityValuation ∧
      ν.onOpens = dirac (point origin) ∧ ρ.onOpens = dirac (point origin) ∧
      ν.zeros = ρ.zeros ∧ ν.IsCocontinuous ∧ ¬ ρ.IsCocontinuous := by
  obtain ⟨ν,ρ,p,q,h,k,c,d,_⟩ := disagree_at_atom
  have e := k.trans h.symm
  exact ⟨ν,ν.midpoint ρ,p,inferInstance,h,(midpoint_opens e).trans h,
    (midpoint_zeros c e).symm,c,mt (midpoint_cocontinuous c e).mp d⟩

end
end LocaleLean.Integration.WideCube
