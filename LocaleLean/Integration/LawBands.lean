/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.LocalChanges

/-! # The projections supplied by Lebesgue decomposition

The absolutely continuous and singular parts commute with addition,
restriction to every region, and multiplication by positive constants.
This makes independent changes of scale on the two parts possible.
-/

open scoped ENNReal
open SigmaCompleteLattice
noncomputable section
namespace SigmaValuation.FiniteLaw
variable {X : Type*} [SigmaFrame X]
  {μ ν ρ τ : FiniteLaw X} {A B : SigmaSublocale X}

theorem AC.add (p : ρ.AC μ) (q : τ.AC μ) : (ρ + τ).AC μ :=
  fun A z => by rw [price_add,p A z,q A z,add_zero]

theorem AC.part (p : ρ.AC μ) (A : SigmaSublocale X) : (ρ.part A).AC μ :=
  (AC.of_le (ρ.part_le _)).trans p

theorem AC.refl (ρ : FiniteLaw X) : ρ.AC ρ := fun _ => id

theorem ac_zero (μ : FiniteLaw X) : (0 : FiniteLaw X).AC μ := fun _ _ => price_zero _

theorem AC.scale (h : ν.AC μ) {r : ℝ≥0∞} (k : r ≠ ∞) :
    (ν.scale r k).AC μ := by
  by_cases e : r = 0
  · rw [eq_zero_of_top (μ := ν.scale r k) (by rw [scale_apply,e,zero_mul])]
    exact ac_zero _
  exact fun A z => by rw [price_scale _ _ e,h A z,mul_zero]

theorem Singular.scale (h : ν.Singular μ) {r : ℝ≥0∞} (k : r ≠ ∞) :
    (ν.scale r k).Singular μ := (h.symm.of_ac ((AC.refl ν).scale k)).symm

theorem ac_iff_cover : ν.AC μ ↔ ∀ ρ, μ.Singular ρ → ν.Singular ρ := by
  refine ⟨fun h _ k => (k.symm.of_ac h).symm,fun t => ac_iff_band.mpr ?_⟩
  exact fun w l s => t w s.symm w l le_rfl

def acPart (μ ν : FiniteLaw X) := (lebesgue μ ν).exists.choose.1

def singularPart (μ ν : FiniteLaw X) := (lebesgue μ ν).exists.choose.2

theorem splitLaw (μ ν : FiniteLaw X) :
    Decomposition μ ν (μ.acPart ν) (μ.singularPart ν) :=
  (lebesgue μ ν).exists.choose_spec

namespace Decomposition
variable (d : Decomposition μ ν ρ τ)
include d

theorem projections : μ.acPart ν = ρ ∧ μ.singularPart ν = τ :=
  (splitLaw _ _).unique d

theorem add {x y z} (e : Decomposition μ x y z) :
    Decomposition μ (ν+x) (ρ+y) (τ+z) :=
  ⟨by rw [add_add_add_comm,d.sum,e.sum],d.ac.add e.ac,d.singular.add e.singular⟩

theorem part (A : SigmaSublocale X) :
    Decomposition μ (ν.part A) (ρ.part A) (τ.part A) :=
  ⟨by rw [← part_add,d.sum],d.ac.part A,d.singular.down (part_le _ _)⟩

theorem scale {r : ℝ≥0∞} (k : r ≠ ∞) :
    Decomposition μ (ν.scale r k) (ρ.scale r k) (τ.scale r k) :=
  ⟨ext fun _ => by rw [add_apply,scale_apply,scale_apply,← mul_add,← add_apply,d.sum,scale_apply],
    d.ac.scale k,d.singular.scale k⟩

end Decomposition

theorem AC.projections (h : ν.AC μ) : μ.acPart ν = ν ∧ μ.singularPart ν = 0 :=
  (show Decomposition μ ν ν 0 from ⟨add_zero _,h,singular_zero _⟩).projections

theorem Singular.projections (h : ν.Singular μ) : μ.acPart ν = 0 ∧ μ.singularPart ν = ν :=
  (show Decomposition μ ν 0 ν from ⟨zero_add _,ac_zero _,h⟩).projections

theorem acPart_mono (μ : FiniteLaw X) : Monotone μ.acPart :=
  fun _ _ l => (splitLaw _ _).greatest_ac.2
    ⟨(splitLaw _ _).greatest_ac.1.1.trans l,(splitLaw _ _).ac⟩

theorem singularPart_mono (μ : FiniteLaw X) : Monotone μ.singularPart :=
  fun _ _ l => (splitLaw _ _).greatest_singular.2
    ⟨(splitLaw _ _).greatest_singular.1.1.trans l,(splitLaw _ _).singular⟩

theorem acPart_le_iff : μ.acPart ν ≤ ρ ↔ ∀ u ≤ ν, u.AC μ → u ≤ ρ :=
  ⟨fun k _ l h => ((splitLaw _ _).greatest_ac.2 ⟨l,h⟩).trans k,
    fun k => k _ (splitLaw _ _).greatest_ac.1.1 (splitLaw _ _).ac⟩

theorem le_acPart_iff : ρ ≤ μ.acPart ν ↔ ρ ≤ ν ∧ ρ.AC μ :=
  ⟨fun k => ⟨k.trans (splitLaw _ _).greatest_ac.1.1,
    (AC.of_le k).trans (splitLaw _ _).ac⟩,fun k => (splitLaw _ _).greatest_ac.2 k⟩

end SigmaValuation.FiniteLaw
end
