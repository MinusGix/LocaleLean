/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.CountablePieces
import LocaleLean.Integration.DisjointLaws

/-! # The zeros of two point laws on disjoint components

Moving old points between the two components preserves every zero
piece and its identification with a countable subset of the old set.
-/

open LocaleLean.Integration SigmaValuation SigmaCompleteLattice
open SigmaSublocale (openSub kernel)
open scoped ENNReal
noncomputable section
namespace CountableRemainder
variable {α β : Type*}

abbrev two (α β : Type*) := SumOpens.mix (law α) (law β)
abbrev Combined (α β : Type*) := SumOpens (Logic α) (Logic β)

theorem fitted (α β : Type*) : SigmaSublocale.IsFitted (Combined α β) :=
  SumOpens.fitted (fit α) (fit β)

theorem complemented (α β : Type*) : ComplementedLattice (Combined α β) where
  exists_isCompl U := by
    obtain ⟨A,c⟩ := (boolean α).exists_isCompl U.1
    obtain ⟨B,d⟩ := (boolean β).exists_isCompl U.2
    exact ⟨(A,B),IsCompl.of_eq (Prod.ext c.inf_eq_bot d.inf_eq_bot)
      (Prod.ext c.sup_eq_top d.sup_eq_top)⟩

def nullOrder (α β : Type*) : Small (α ⊕ β) ≃o ↥(two α β).nullPieces :=
  split.trans (((pieces α).prodCongr (pieces β)).trans (SumOpens.pieces _ _))

def sameZeros {γ δ : Type*} (e : α ⊕ β ≃ γ ⊕ δ) :
    ↥(two α β).nullPieces ≃o ↥(two γ δ).nullPieces :=
  (nullOrder _ _).symm.trans ((rename e).trans (nullOrder _ _))

def regroup (α β : Type*) : ↥(two α β).nullPieces ≃o ↥(two (α ⊕ β) Empty).nullPieces :=
  sameZeros (Equiv.sumEmpty (α ⊕ β) Empty).symm

theorem tip_complemented (α : Type*) [Countable α] : IsComplemented (tip α) := by
  apply (Order.BoundedJoinIdeal.complemented_iff_greatest (Order.basis_regions _) _).mpr
  let x : Small α := ⟨Set.univ,Set.countable_univ⟩
  refine ⟨⟨(pieces α x).val,(Order.BoundedJoinIdeal.avoids_iff (tip_atom α)).mpr
    (misses_tip.mp (pieces α x).property)⟩,fun y => ?_⟩
  let z : (law α).nullPieces := ⟨y.val,misses_tip.mpr
    ((Order.BoundedJoinIdeal.avoids_iff (tip_atom α)).mp y.property)⟩
  exact (show z ≤ pieces α x from (pieces α).symm_apply_le.mp (Set.subset_univ _))

theorem joined_iff (α : Type*) :
    sSup (law α).nullPieces = ⊤ ↔ ¬ IsComplemented (tip α) := by
  have h : (law α).nullPieces = Order.BoundedJoinIdeal.avoids (tip α) :=
    Set.ext fun _ => misses_tip.trans (Order.BoundedJoinIdeal.avoids_iff (tip_atom α)).symm
  rw [h,Order.BoundedJoinIdeal.covers_iff_no_complement (Order.basis_regions _) (tip_atom α)]

theorem total_both (α β : Type*) [Uncountable α] [Uncountable β] :
    sSup (two α β).nullPieces = ⊤ :=
  (SumOpens.null_cover_iff _ _).mpr ⟨(joined_iff _).mpr (tip_not_complemented _),
    (joined_iff _).mpr (tip_not_complemented _)⟩

theorem total_fails (α β : Type*) [Countable β] : sSup (two α β).nullPieces ≠ ⊤ :=
  fun h => (joined_iff β).mp (((SumOpens.null_cover_iff _ _).mp h).2) (tip_complemented _)

end CountableRemainder
end
