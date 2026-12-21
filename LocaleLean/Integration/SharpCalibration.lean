/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.TableIsomorphism
import LocaleLean.Integration.SingularScaling

/-! # The exact obstruction to pricing from addition and reference laws

Whenever a finite law is singular to all the references, there is
a symmetry doubling it while fixing all of them, preserving addition
and every idempotent. Thus failure of the certificate formula is a
genuine ambiguity of the data.
-/

open scoped ENNReal
open SigmaValuation SigmaCompleteLattice NullMixtures
noncomputable section

namespace SigmaValuation.FiniteLaw
variable {X : Type*} [SigmaFrame X] {H : Set (FiniteLaw X)}
  {μ ν : FiniteLaw X} {p q : SigmaValuation X} {x : X} {t : ℝ≥0∞}

theorem changeScale_binary {r : ℝ≥0∞} (fin : r ≠ ∞) (pos : r ≠ 0)
    (μ : FiniteLaw X) (b : SigmaValuation X) (m : b.plus b = b) :
    μ.changeScale fin pos b = b := by
  refine SigmaValuation.ext fun y => ?_
  rcases idempotent_iff.mp m y with k|k
  · exact ((changeScale_zero _ _ _ _ _).mpr k).trans k.symm
  exact ((changeScale_infty _ _ _ _ _).mpr k).trans k.symm

/-- Double the absolutely continuous part, fixing the singular part. -/
def doubleAC (ν : FiniteLaw X) : SigmaValuation X ≃ SigmaValuation X :=
  (ν.changeScale (r := 2⁻¹) (by simp) (by simp)).trans
    (changeScale (r := 2) 0 (by simp) (by simp))

theorem doubleAC_add (ν : FiniteLaw X) (p q : SigmaValuation X) :
    ν.doubleAC (p.plus q) = (ν.doubleAC p).plus (ν.doubleAC q) := by
  simp only [doubleAC,Equiv.trans_apply,changeScale_plus]

theorem doubleAC_binary (ν : FiniteLaw X) (b : SigmaValuation X) (m : b.plus b = b) :
    ν.doubleAC b = b := by
  simp only [doubleAC,Equiv.trans_apply,changeScale_binary _ _ _ b m]

theorem doubleAC_singular (k : μ.Singular ν) : ν.doubleAC μ.val = μ.val := by
  rw [doubleAC,Equiv.trans_apply,changeScale_finite,k.scaled,changeScale_finite,
    (singular_zero _).symm.scaled]
  exact congrArg val (ext fun y => by
    rw [scale_apply,scale_apply,← mul_assoc,ENNReal.mul_inv_cancel (by simp) (by simp),one_mul])

theorem doubleAC_self (ν : FiniteLaw X) : ν.doubleAC ν.val = ν.val.plus ν.val := by
  rw [doubleAC,Equiv.trans_apply,changeScale_reference,changeScale_finite,
    (singular_zero _).symm.scaled]
  exact SigmaValuation.ext fun y => by rw [scale_apply,two_mul,plus_apply]

theorem doubleAC_fixed (k : ν.doubleAC ν.val = ν.val) : ν = 0 := by
  rw [doubleAC_self] at k
  exact eq_zero_of_top (absorbs_iff.mp k _ (ν.ne_top _))

/-- Every symmetry acting trivially on the named laws and all
idempotents acts trivially on the entire table. -/
def Rigid (H : Set (FiniteLaw X)) :=
  ∀ e : SigmaValuation X ≃ SigmaValuation X,
    (∀ p q, e (p.plus q) = (e p).plus (e q)) →
    (∀ b, b.plus b = b → e b = b) → (∀ μ ∈ H, e μ.val = μ.val) → ∀ p, e p = p

theorem rigid_iff : Rigid H ↔ Total H := by
  refine ⟨fun h ν k => doubleAC_fixed ?_,fun h _ a b m => fixed_of_formula h.read a b m⟩
  exact h ν.doubleAC ν.doubleAC_add ν.doubleAC_binary
    (fun μ m => doubleAC_singular (k μ m).symm) ν.val

theorem controls_iff_rigid : μ.Controls ↔ Rigid {μ} := by rw [rigid_iff,total_singleton]

theorem recoverPrice_iff :
    (∀ p x, recoverPrice plus atZero (marked H) x p = p x) ↔ Total H := by
  exact ⟨fun h => rigid_iff.mp fun _ => fixed_of_formula h,Total.read⟩

end SigmaValuation.FiniteLaw
end
