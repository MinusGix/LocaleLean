/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.RestoreSymmetries
import LocaleLean.Integration.ExtremeProbabilities
import LocaleLean.Integration.PointMixtures

/-! # Reconstructing all regions from the Boolean zeros of one extreme law

No countability, extension or separation hypothesis is needed. The
order also remembers the law and whether the point is complemented.
-/

open scoped ENNReal
open SigmaValuation SigmaCompleteLattice NullMixtures
noncomputable section

open Order BoundedJoinIdeal

namespace ProbabilityLaw
variable {X Y : Type*} [SigmaFrame X] [SigmaFrame Y]
  {p : ProbabilityLaw X} {q : ProbabilityLaw Y}

def booleanZeros (p : ProbabilityLaw X) :=
  {A : SigmaSublocale X | p.finite.price A = 0}

theorem point_zeros (x : Point X) :
    (atPoint x).booleanZeros = avoids (SigmaSublocale.kernel x) :=
  Set.ext fun _ => (FiniteLaw.point_zero x).trans (avoids_iff x.kernel_atom).symm

theorem extreme_zeros (h : Extreme mix p) :
    p.booleanZeros = avoids p.finite.carrier ∧ IsAtom p.finite.carrier := by
  obtain ⟨x,rfl⟩ := extreme_iff_point.mp h
  change _ = avoids (FiniteLaw.pointLaw x).carrier ∧ IsAtom (FiniteLaw.pointLaw x).carrier
  rw [FiniteLaw.point_carrier]
  exact ⟨point_zeros x,x.kernel_atom⟩

def identify (h : Extreme mix p) :
    ↥(avoids p.finite.carrier) ≃o ↥p.booleanZeros :=
  Set.orderIsoOfEq _ _ (extreme_zeros h).1.symm

/-- The first coordinate is the ideal trace. The second is positivity. -/
def recoverZeros (h : Extreme mix p) : SigmaSublocale X ≃o WithPoint p.booleanZeros :=
  (restoreAtom (basis_regions X) (extreme_zeros h).2).trans (withPointCongr (identify h))

theorem recover_point (h : Extreme mix p) :
    recoverZeros h p.finite.carrier = added p.booleanZeros := by
  rw [recoverZeros,OrderIso.trans_apply,restore_extra,withPoint_added]

theorem recover_piece (h : Extreme mix p) (N : p.booleanZeros) :
    recoverZeros h N.val = old N := by
  obtain ⟨x,rfl⟩ := (identify h).surjective N
  change withPointCongr (identify h)
    (restoreAtom (basis_regions X) (extreme_zeros h).2 x.val) = _
  rw [restore_old,withPoint_old]

open Classical in
theorem recover_price (h : Extreme mix p) (A : SigmaSublocale X) :
    p.finite.price A = if (recoverZeros h A).val.2 then 1 else 0 := by
  change p.finite.price A = if p.finite.carrier ≤ A then 1 else 0
  split
  · exact (FiniteLaw.full_iff.mpr ‹_›).trans p.top
  change A ∈ p.booleanZeros
  rw [(extreme_zeros h).1]
  exact (avoids_iff (extreme_zeros h).2).mpr ‹_›

theorem unique_extension (h : Extreme mix p) (k : Extreme mix q)
    (e : ↥p.booleanZeros ≃o ↥q.booleanZeros) :
    ∃! H : SigmaSublocale X ≃o SigmaSublocale Y, ∀ x : p.booleanZeros, H x.val = (e x).val := by
  let f := (identify h).trans (e.trans (identify k).symm)
  obtain ⟨H,m,u⟩ := unique_lift (basis_regions X) (basis_regions Y) (extreme_zeros h).2
    (extreme_zeros k).2 f
  refine ⟨H,?_,fun K l => u _ (fun x => l (identify h x))⟩
  intro x
  obtain ⟨y,rfl⟩ := (identify h).surjective x
  exact m y

end ProbabilityLaw
end
