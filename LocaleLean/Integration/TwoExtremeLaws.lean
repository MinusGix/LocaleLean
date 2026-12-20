/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.TwoPointFailure
import LocaleLean.Integration.MixtureContinuity
import LocaleLean.Integration.PointJoins

/-! # Ordinary and Boolean zeros of a midpoint of extreme probabilities -/

open SigmaValuation SigmaValuation.FiniteLaw NullMixtures
open SigmaSublocale (kernel)
open scoped ENNReal
noncomputable section
namespace ProbabilityLaw
variable {X : Type*} [SigmaFrame X] (x y : Point X) (A : SigmaSublocale X)

theorem mixed_zeros : A ∈ (mix (atPoint x) (atPoint y)).booleanZeros ↔
    ¬ kernel x ≤ A ∧ ¬ kernel y ≤ A := by
  change (mix _ _).finite.price A = 0 ↔ _
  rw [price_mix,mul_eq_zero,or_iff_right (by simp),add_eq_zero]
  exact and_congr (point_zero x) (point_zero y)

theorem same_if_fitted (h : SigmaSublocale.IsFitted X) (p : ProbabilityLaw X) :
    p.val.nullPieces = p.booleanZeros := by
  ext A
  change p.finite.val.outerSub A = 0 ↔ p.finite.price A = 0
  rw [p.finite.ordinary_iff.mpr (p.val.approximate_of_fitted h)]

theorem positive_atoms {p q : ProbabilityLaw X} (h : Extreme mix p) (k : Extreme mix q)
    (a : IsAtom A) :
    (mix p q).finite.price A ≠ 0 ↔ A = p.finite.carrier ∨ A = q.finite.carrier := by
  obtain ⟨x,rfl⟩ := extreme_iff_point.mp h
  obtain ⟨y,rfl⟩ := extreme_iff_point.mp k
  change (¬ A ∈ (mix _ _).booleanZeros) ↔
    A = (pointLaw x).carrier ∨ A = (pointLaw y).carrier
  rw [mixed_zeros,point_carrier,point_carrier,not_and_or,not_not,not_not]
  exact or_congr ⟨fun l => ((a.le_iff.mp l).resolve_left x.kernel_ne_bot).symm,
    fun e => e.ge⟩ ⟨fun l => ((a.le_iff.mp l).resolve_left y.kernel_ne_bot).symm,
      fun e => e.ge⟩

end ProbabilityLaw

namespace CountableRemainder
open ProbabilityLaw
variable (α β : Type*)

instance : (law α).IsProbabilityValuation := by unfold law; infer_instance

def fstPoint : Point (Combined α β) :=
  (added α).comp {
    toFun := Prod.fst
    map_bot' := rfl
    map_top' := rfl
    map_inf' := fun _ _ => rfl
    map_σSup' := fun _ => rfl }

def sndPoint : Point (Combined α β) :=
  (added β).comp {
    toFun := Prod.snd
    map_bot' := rfl
    map_top' := rfl
    map_inf' := fun _ _ => rfl
    map_σSup' := fun _ => rfl }

def fair : ProbabilityLaw (Combined α β) := ⟨two α β,inferInstance⟩

theorem fair_mix :
    fair α β = mix (ProbabilityLaw.atPoint (fstPoint α β))
      (ProbabilityLaw.atPoint (sndPoint α β)) := by
  ext U
  rw [mix_apply]
  exact ENNReal.div_eq_inv_mul.trans (mul_comm _ _)

theorem distinct : fstPoint α β ≠ sndPoint α β := by
  intro e
  have t : fstPoint α β (⊤,⊥) := (added α).map_top.symm.mp trivial
  rw [e] at t
  exact (added β).map_bot.mp t

theorem two_extreme :
    ∃ p q, Extreme mix p ∧ Extreme mix q ∧ p ≠ q ∧ fair α β = mix p q :=
  ⟨_,_,dirac_extreme _,dirac_extreme _,fun h => distinct _ _
    (atPoint_injective h),fair_mix _ _⟩

theorem ordinary_boolean : (two α β).nullPieces = (fair α β).booleanZeros :=
  same_if_fitted (fitted α β) (fair α β)

theorem concrete :
    Nonempty (↥(fair ℝ ℝ).booleanZeros ≃o ↥(fair (ℝ ⊕ ℝ) Empty).booleanZeros) ∧
    ¬ Nonempty (SigmaSublocale (Combined ℝ ℝ) ≃o SigmaSublocale (Combined (ℝ ⊕ ℝ) Empty)) := by
  rw [← ordinary_boolean ℝ ℝ,← ordinary_boolean (ℝ ⊕ ℝ) Empty]
  exact ⟨⟨regroup _ _⟩,different⟩

end CountableRemainder
end
