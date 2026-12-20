/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.PriceRemainder

/-! # Sums and finite scalar factors for infinite region prices

The arithmetic operations below preserve the filtered meet condition
with one finite member, including when the total price is infinite.
-/

open scoped ENNReal
open SigmaCompleteLattice
noncomputable section
namespace SigmaValuation

section
variable {L : Type*} [SigmaCompleteLattice L] (ρ τ : SigmaValuation L)

def plus : SigmaValuation L where
  toFun Z := ρ Z + τ Z
  map_bot' := by simp
  monotone' := fun _ _ l => add_le_add (ρ.mono l) (τ.mono l)
  modular' A B := by
    rw [add_add_add_comm,ρ.modular,τ.modular,add_add_add_comm]
  σcontinuous' f m := by
    rw [ρ.σcontinuous m,τ.σcontinuous m]
    exact ENNReal.iSup_add_iSup_of_monotone (fun _ _ l => ρ.mono (m l))
      (fun _ _ l => τ.mono (m l))

def times (r : ℝ≥0∞) : SigmaValuation L where
  toFun Z := r * ρ Z
  map_bot' := by simp
  monotone' := fun _ _ l => mul_le_mul_right (ρ.mono l) _
  modular' A B := by rw [← mul_add,← mul_add,ρ.modular]
  σcontinuous' f m := by rw [ρ.σcontinuous m,ENNReal.mul_iSup]

theorem plus_apply (A : L) : ρ.plus τ A = ρ A + τ A := rfl

theorem times_apply (r : ℝ≥0∞) (A : L) : ρ.times r A = r * ρ A := rfl

instance [ρ.IsFiniteValuation] [τ.IsFiniteValuation] : (ρ.plus τ).IsFiniteValuation :=
  ⟨ENNReal.add_ne_top.mpr ⟨ρ.measure_ne_top _,τ.measure_ne_top _⟩⟩

end

namespace IsCocontinuousOnFinite
variable {L : Type*} [CompleteLattice L] {ρ τ : SigmaValuation L}

theorem plus (h : ρ.IsCocontinuousOnFinite) (g : τ.IsCocontinuousOnFinite) :
    (ρ.plus τ).IsCocontinuousOnFinite := by
  rintro S d ne ⟨C,m,f⟩
  have p := h S d ne ⟨C,m,le_self_add.trans_lt f⟩
  have q := g S d ne ⟨C,m,le_add_self.trans_lt f⟩
  unfold IsCocontinuousOn at *
  simp only [plus_apply,p,q]
  have t : (⨅ x : S, ρ x) + (⨅ x : S, τ x) = ⨅ x : S, ρ x + τ x := by
    apply ENNReal.iInf_add_iInf
    intro i j
    obtain ⟨k,b,l,r⟩ := d _ i.property _ j.property
    exact ⟨⟨k,b⟩,add_le_add (ρ.mono l) (τ.mono r)⟩
  simpa only [iInf_subtype] using t

theorem times (h : ρ.IsCocontinuousOnFinite) {r : ℝ≥0∞} (k : r ≠ ∞) :
    (ρ.times r).IsCocontinuousOnFinite := by
  rintro S d ne ⟨C,m,f⟩
  unfold IsCocontinuousOn
  have : Nonempty S := ⟨⟨C,m⟩⟩
  simp only [times_apply]
  by_cases b : r = 0
  · simp only [b,zero_mul]
    exact le_antisymm zero_le (iInf₂_le_of_le C m le_rfl)
  have c : ρ C ≠ ∞ := fun e => f.ne (by rw [times_apply,e,ENNReal.mul_top b])
  have e := h S d ne ⟨C,m,lt_top_iff_ne_top.mpr c⟩
  unfold IsCocontinuousOn at e
  rw [e]
  have eq : r * (⨅ x : S, ρ x) = ⨅ x : S, r * ρ x :=
    ENNReal.mul_iInf (fun l => (k l).elim)
  simpa only [iInf_subtype] using eq

end IsCocontinuousOnFinite

end SigmaValuation
end
