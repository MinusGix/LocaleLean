/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.PointZeros
import LocaleLean.Integration.IdealAvoidance
import LocaleLean.Regularity

/-! # When the ordinary zeros recover a point by the same formula

For the law at x the ordinary zeros avoid the generalized closed hull
of x. They equal its Boolean zeros precisely when the hull is x.
-/

open scoped ENNReal
open SigmaValuation SigmaValuation.FiniteLaw Order LocaleLean.Integration
open SigmaSublocale (openSub)
noncomputable section
namespace Point
variable {X Y Z : Type*} [SigmaFrame X] [SigmaFrame Y] [SigmaFrame Z]
  {A B : SigmaSublocale X} {x y : Point X}
open SigmaSublocale (closedSub)
open BoundedJoinIdeal ProbabilityLaw

/-- The meet of the closed regions containing the point. -/
def closureRegion (x : Point X) := generalizedClosed x.kernel

theorem in_closureRegion (x : Point X) : SigmaSublocale.kernel x ≤ closureRegion x := by
  refine le_generalizedClosed fun u n => (closedSub_isCompl_openSub u).le_left_iff.mpr ?_
  exact x.kernel_atom.not_le_iff_disjoint.mp fun l => n ((x.kernel_le_open_iff u).mp l)

theorem dirac_ordinary (x : Point X) :
    (dirac x).nullPieces = avoids (closureRegion x) := by
  refine Set.ext fun A => Iff.trans ?_ (x.kernel.avoids_generalized (A := A)).symm
  refine ⟨fun z => ?_,?_⟩
  · by_contra n
    have l : 1 ≤ (dirac x).outerSub A := by
      refine le_iInf₂ fun u h => ?_
      change 1 ≤ dirac x u
      rw [dirac_apply,ite_eq_left (by_contra fun k => n ⟨u,k,h⟩)]
    exact one_ne_zero (le_zero_iff.mp (l.trans_eq z))
  rintro ⟨u,k,t⟩
  exact le_zero_iff.mp (((dirac x).outerSub_le_of_le t).trans_eq
    ((dirac_apply x u).trans (ite_eq_right (show ¬ x u from k))))

def ordinaryUpper (x : Point X) :
    Set.Ici (closureRegion x) ≃o BoundedJoinIdeal (dirac x).nullPieces :=
  (upper (basis_regions X) _).trans (congr (Set.orderIsoOfEq _ _ (dirac_ordinary x).symm))

theorem same_zeros (x : Point X) :
    (dirac x).nullPieces = (ProbabilityLaw.atPoint x).booleanZeros ↔
      closureRegion x = SigmaSublocale.kernel x := by
  rw [dirac_ordinary,point_zeros,(avoids_injective (basis_regions X)).eq_iff]

theorem closure_test (x : Point X) :
    closureRegion x = SigmaSublocale.kernel x ↔
      ∀ u : X, x u → ∃ v : X, ¬ x v ∧ v ⊔ u = ⊤ := by
  constructor
  · intro e u t
    have h : Disjoint (closedSub u) (closureRegion x) := by
      rw [e]
      exact (closedSub_isCompl_openSub u).disjoint.mono_right ((x.kernel_le_open_iff u).mpr t)
    obtain ⟨v,n,l⟩ := x.kernel.avoids_generalized.mp h
    exact ⟨v,n,SigmaSublocale.closedSub_le_openSub_iff.mp l⟩
  intro h
  refine le_antisymm (fun u v (k : x u = x v) => ?_) (in_closureRegion x)
  classical
  have d (a : X) : (closureRegion x).rel a (if x a then ⊤ else ⊥) := by
    rw [closureRegion,generalizedClosed_rel]
    split
    · obtain ⟨b,n,t⟩ := h a ‹_›
      exact ⟨b,n,by rw [top_sup_eq,sup_comm,t]⟩
    exact ⟨a,‹_›,by rw [bot_sup_eq,sup_idem]⟩
  have h₁ := d u
  rw [k] at h₁
  exact (closureRegion x).trans h₁ ((closureRegion x).symm (d v))

theorem closed_of_fitted (fit : SigmaSublocale.IsFitted X) (x : Point X) :
    closureRegion x = SigmaSublocale.kernel x := by
  apply (closure_test x).mpr
  intro u m
  by_contra n
  have l : SigmaSublocale.kernel x ≤ closedSub u := by
    refine fit _ _ (fun v l => (x.kernel_le_open_iff v).mpr ?_)
    exact by_contra fun k => n ⟨v,k,SigmaSublocale.closedSub_le_openSub_iff.mp l⟩
  exact x.kernel_ne_bot (bot_unique ((closedSub_isCompl_openSub u).disjoint l
    ((x.kernel_le_open_iff u).mpr m)))

def restoreClosed (c : closureRegion x = SigmaSublocale.kernel x) :
    SigmaSublocale X ≃o WithPoint (dirac x).nullPieces :=
  (recoverZeros (dirac_extreme x)).trans
    (withPointCongr (Set.orderIsoOfEq _ _ ((same_zeros x).mpr c).symm))

end Point
end
