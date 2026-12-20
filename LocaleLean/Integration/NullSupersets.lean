/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.AvoidMeets
import LocaleLean.Integration.IntervalIsomorphisms
import LocaleLean.Integration.NullAtoms
import LocaleLean.Integration.ConditioningFitted
import LocaleLean.SigmaSublocale.IdealLattice

/-! # The upper cone of a null region

A region containing no nonempty intersection of two regular regions
is recovered from the order of its null supersets, even just those
which are Gδ. This holds for every countably based, clopen-generated
pointless logic carrying a faithful finite valuation.
-/

open Order SigmaSublocale LocaleLean.Integration
noncomputable section
namespace SigmaValuation

variable {X : Type*} [SigmaFrame X] (μ : SigmaValuation X)
  {A K : SigmaSublocale X}
local notation "L" => SigmaSublocale X

def nullAbove (A : L) : Set μ.nullPieces := {x | A ≤ x.val}

def exactAbove (A : L) : Set μ.exactPieces := {x | A ≤ x.val.val}

theorem tests_top (fit : IsFitted X) (A : L) : RelativeTests A ⊤ ↔ IsGDelta A := by
  rw [relative_iff_gdelta fit]
  simp

def aboveIso (h : μ.outerSub A = 0) : μ.samePrice A ⊤ ≃o ↥(μ.nullAbove A) where
  toFun z := ⟨⟨_,z.property.2.trans h⟩,z.property.1.1⟩
  invFun z := ⟨z.val.val,⟨z.property,le_top⟩,
    (show μ.outerSub z.val.val = 0 from z.val.property).trans h.symm⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

def aboveExactIso (h : μ.outerSub A = 0) (fit : IsFitted X) :
    μ.relativeExact A ⊤ ≃o ↥(μ.exactAbove A) where
  toFun z := ⟨⟨(μ.aboveIso h z.val).val,(tests_top fit _).mp z.property⟩,
    z.val.property.1.1⟩
  invFun z := ⟨(μ.aboveIso h).symm ⟨_,z.property⟩,(tests_top fit _).mpr z.val.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

variable [μ.IsFiniteValuation] (f : Random.IsFaithful μ) (g : ClopenGenerated X)
  (a : ∀ Z : SigmaSublocale X, ¬ IsAtom Z) (b : SigmaFrame.HasCountableBasis X)

namespace UpperRecovery

def trace : L ≃o BoundedJoinIdeal μ.nullPieces :=
  BoundedJoinIdeal.orderIso b.generated μ.nullPieces_lower μ.nullPieces_closed (cover μ g a b)

theorem mem_trace (x : L) (p : μ.nullPieces) :
    p ∈ (trace μ g a b x).val ↔ p.val ≤ x := Iff.rfl

include f g a b in
theorem covered (c : HasCountableSubcover K) (l : A ≤ K) :
    A ∈ withoutMeets Bool L := by
  have t := (RegularAvoidance.withoutMeets_join f g b Bool).trans (cover μ g a b)
  exact withoutMeets_lower _ _ l
    (c.mem (withoutMeets_lower _ _) (RegularAvoidance.withoutMeets_closed f g b Bool) t)

variable (z : μ.outerSub A = 0)

def ideals : Set.Icc A ⊤ ≃o BoundedJoinIdeal (μ.nullAbove A) :=
  (μ.samePriceIdeals le_top (trace μ g a b) (mem_trace μ g a b)).trans
    (BoundedJoinIdeal.congr (μ.aboveIso z))

def filters : Set.Icc A ⊤ ≃o BoundedJoinIdeal (SigmaFilter (μ.exactAbove A)) :=
  (μ.samePriceIdeals le_top (trace μ g a b) (mem_trace μ g a b)).trans
    (BoundedJoinIdeal.congr ((μ.relativeFilters A ⊤).trans
      (SigmaFilter.congr (μ.aboveExactIso z (Conditioning.fitted_of_clopens g)))))

variable (w : A ∈ withoutMeets Bool (SigmaSublocale X))
variable {M : Type*} [CompleteLattice M] (e : Set.Icc A ⊤ ≃o M)

def recover : L ≃o PartitionCompletion M :=
  IntervalWitness.recoverUpper e (rare_of_withoutMeets w) (noBoundary_of_withoutMeets w)
    (basis_regions X) countableMeets_bot (hitTests_regions b).sound

theorem recover_evaluate (x : L) :
    PartitionCompletion.evaluate (recover b w e x) =
      e (intervalProjection le_top x) :=
  IntervalWitness.evaluate_upper e (rare_of_withoutMeets w) (noBoundary_of_withoutMeets w)
    (basis_regions X) countableMeets_bot (hitTests_regions b).sound x

theorem mark :
    IsGreatest {z : PartitionCompletion M | PartitionCompletion.evaluate z = ⊥}
      (recover b w e A) :=
  IntervalWitness.recover_mark e (rare_of_withoutMeets w) (noBoundary_of_withoutMeets w)
    (basis_regions X) countableMeets_bot (hitTests_regions b).sound

def fromNullAbove : L ≃o PartitionCompletion (BoundedJoinIdeal (μ.nullAbove A)) :=
  recover b w (ideals μ g a b (RegularAvoidance.withoutMeets_null f g Bool w))

def fromExactAbove :
    L ≃o PartitionCompletion (BoundedJoinIdeal (SigmaFilter (μ.exactAbove A))) :=
  recover b w (filters μ g a b (RegularAvoidance.withoutMeets_null f g Bool w))

end UpperRecovery
end SigmaValuation
end
