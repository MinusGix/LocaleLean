/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.LawBands

/-! # Changing the unit of mass on a singular summand

Any finite positive change of scale on the singular part gives an
additive automorphism of all laws. It preserves every zero and every
infinite value and fixes every finite law absolutely continuous with
respect to the reference.
-/

open scoped ENNReal
open SigmaCompleteLattice
noncomputable section
namespace SigmaValuation.FiniteLaw
variable {X : Type*} [SigmaFrame X]
  {μ ν ρ τ : FiniteLaw X} {A B : SigmaSublocale X}
variable {r : ℝ≥0∞} (fin : r ≠ ∞) (pos : r ≠ 0)

def rescale (μ ν : FiniteLaw X) (fin : r ≠ ∞) :=
  μ.acPart ν + (μ.singularPart ν).scale r fin

theorem rescale_of (k : Decomposition μ ν ρ τ) :
    μ.rescale ν fin = ρ + τ.scale r fin := by
  rw [rescale,k.projections.1,k.projections.2]

theorem AC.fixed (h : ν.AC μ) : μ.rescale ν fin = ν := by
  rw [rescale,h.projections.1,h.projections.2]
  exact ext fun _ => by rw [add_apply,scale_apply,zero_apply,mul_zero,add_zero]

theorem Singular.scaled (h : ν.Singular μ) :
    μ.rescale ν fin = ν.scale r fin := by
  rw [rescale,h.projections.1,h.projections.2,zero_add]

def scaleSingular (μ : FiniteLaw X) (fin : r ≠ ∞) (pos : r ≠ 0) : LocalChange X where
  act ν := μ.rescale ν fin
  add ν ρ := by
    rw [rescale_of fin ((splitLaw μ ν).add (splitLaw μ ρ)),rescale,rescale,add_add_add_comm]
    congr 1
    exact ext fun x => by rw [add_apply,scale_apply,scale_apply,scale_apply,add_apply,mul_add]
  cut ν x := by
    rw [rescale_of fin ((splitLaw μ ν).part _),rescale,part_add,part_scale _ _ pos]
  lower := by
    refine ⟨1+r⁻¹,ENNReal.add_ne_top.mpr
      ⟨ENNReal.one_ne_top,ENNReal.inv_ne_top.mpr pos⟩,fun ν x => ?_⟩
    have e : ν x = μ.acPart ν x + μ.singularPart ν x :=
      congrArg (fun u : FiniteLaw X => u x) (splitLaw μ ν).sum.symm
    rw [e,rescale,add_apply,scale_apply,mul_add]
    refine add_le_add ?_ ?_
    · exact (one_mul _).ge.trans (mul_le_mul_left le_self_add _)
    exact le_trans (le_of_eq (show μ.singularPart ν x =
        r⁻¹ * (r * μ.singularPart ν x) by rw [← mul_assoc,ENNReal.inv_mul_cancel pos fin,one_mul]))
      (mul_le_mul_left le_add_self _)

theorem rescale_inverse (μ ν : FiniteLaw X) {t : ℝ≥0∞} (k : t ≠ ∞)
    (e : t * r = 1) : μ.rescale (μ.rescale ν fin) k = ν := by
  have d := splitLaw μ ν
  have a : Decomposition μ (μ.rescale ν fin) (μ.acPart ν) ((μ.singularPart ν).scale r fin) :=
    ⟨rfl,d.ac,d.singular.scale _⟩
  rw [rescale_of k a]
  refine Eq.trans ?_ d.sum
  congr 1
  exact ext fun _ => by rw [scale_apply,scale_apply,← mul_assoc,e,one_mul]

def changeScale (μ : FiniteLaw X) (fin : r ≠ ∞) (pos : r ≠ 0) :
    SigmaValuation X ≃ SigmaValuation X where
  toFun := (μ.scaleSingular fin pos).extend
  invFun := (μ.scaleSingular (ENNReal.inv_ne_top.mpr pos) (ENNReal.inv_ne_zero.mpr fin)).extend
  left_inv p := LocalChange.extend_leftInverse _ p fun ν =>
    rescale_inverse _ μ ν _ (ENNReal.inv_mul_cancel pos fin)
  right_inv p := LocalChange.extend_leftInverse _ p fun ν =>
    rescale_inverse _ μ ν _ (ENNReal.mul_inv_cancel pos fin)

theorem changeScale_finite (μ ν : FiniteLaw X) :
    μ.changeScale fin pos ν.val = (μ.rescale ν fin).val :=
  (μ.scaleSingular fin pos).extend_finite ν

theorem changeScale_plus (μ : FiniteLaw X) (p q : SigmaValuation X) :
    μ.changeScale fin pos (p.plus q) =
      (μ.changeScale fin pos p).plus (μ.changeScale fin pos q) :=
  (μ.scaleSingular fin pos).extend_add p q

theorem changeScale_zero (μ : FiniteLaw X) (p x) :
    μ.changeScale fin pos p x = 0 ↔ p x = 0 :=
  (μ.scaleSingular fin pos).extend_zero p

theorem changeScale_infty (μ : FiniteLaw X) (p x) :
    μ.changeScale fin pos p x = ∞ ↔ p x = ∞ :=
  not_iff_not.mp ((μ.scaleSingular fin pos).finite_iff p)

theorem changeScale_reference (μ : FiniteLaw X) :
    μ.changeScale fin pos μ.val = μ.val := by
  rw [changeScale_finite,(AC.refl μ).fixed]

end SigmaValuation.FiniteLaw
end
