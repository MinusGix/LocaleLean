/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.IdealAvoidance
import LocaleLean.Integration.BooleanNulls
import LocaleLean.Integration.Adherence

/-! # Intrinsic observables and null opens for Boolean presentations

All complemented regions are open. Even on the bare order of null
pieces one can recognize the null opens by relative complements.
The same local argument works for any lower family cofinally bounded
by complemented pieces.
-/

namespace Order
variable {P L : Type*} [PartialOrder P] [Coframe L]

/-- Relative complementation in every principal interval containing x. -/
def LocallyComplemented (x : P) :=
  ∀ y : P, x ≤ y → ∃ z : P, IsLUB {x,z} y ∧
    ∀ p : P, p ≤ x → p ≤ z → ∀ q : P, p ≤ q

theorem locally_iff {D : Set L} (h : IsLowerSet D) (x : D)
    (k : ∃ y : D, x ≤ y ∧ IsComplemented y.val) :
    LocallyComplemented x ↔ IsComplemented x.val := by
  obtain ⟨y,l,W,c⟩ := k
  constructor
  · intro t
    obtain ⟨z,b,d⟩ := t y l
    have a := b.1 (Set.mem_insert_of_mem x (Set.mem_singleton z))
    let v : D := ⟨x.val ⊔ z.val,h (sup_le l a) y.property⟩
    have e : x.val ⊔ z.val = y.val := le_antisymm (sup_le l a)
      (b.2 (show v ∈ upperBounds {x,z} from by
        rintro _ (rfl|rfl)
        · exact le_sup_left
        exact le_sup_right))
    have i : Disjoint x.val z.val := by
      refine fun p g m => d ⟨p,h g x.property⟩ g m ⟨⊥,h bot_le x.property⟩
    exact ⟨z.val ⊔ W,IsCompl.of_eq
      (disjoint_sup_right.mpr ⟨i,c.disjoint.mono_left l⟩).eq_bot
      (by rw [← sup_assoc,e,c.sup_eq_top])⟩
  rintro ⟨w,m⟩ y g
  let z : D := ⟨y.val ⊓ w,h inf_le_left y.property⟩
  refine ⟨z,⟨?_,fun q r => ?_⟩,fun p t u q =>
    (m.disjoint t ((show p.val ≤ y.val ⊓ w from u).trans inf_le_right)).trans bot_le⟩
  · rintro _ (rfl|rfl)
    · exact g
    exact inf_le_left
  have e : x.val ⊔ y.val ⊓ w = y.val := by
    rw [sup_inf_left,m.sup_eq_top,inf_top_eq,sup_eq_right.mpr (show x.val ≤ y.val from g)]
  exact e.ge.trans (sup_le (r (Set.mem_insert _ _))
    (r (Set.mem_insert_of_mem x (Set.mem_singleton z))))

end Order

open SigmaSublocale (IsFitted openSub closedSub openSub_eq_closedSub)
open Order LocaleLean.Integration
noncomputable section
namespace SigmaSublocale
variable {X : Type*} [SigmaFrame X] (c : ComplementedLattice X)
include c

theorem boolean_closed (A : SigmaSublocale X) :
    generalizedClosed (generalizedClosedStar A) = A := by
  refine le_antisymm (Conditioning.fitted_boolean c _ _ ?_)
    (le_generalizedClosed_generalizedClosedStar _)
  intro U l
  obtain ⟨W,k⟩ := c.exists_isCompl U
  rw [openSub_eq_closedSub k] at l ⊢
  exact (le_genClosure_iff _ _).mp le_rfl W l

theorem boolean_open {A : SigmaSublocale X} :
    IsComplemented A ↔ ∃ u, openSub u = A := by
  refine ⟨fun h => ?_,?_⟩
  · rw [← boolean_closed c A] at h ⊢
    obtain ⟨v,e⟩ := (SigmaIdeal.complemented_iff_principal _).mp h
    rw [← e,generalizedClosed_principal]
    obtain ⟨u,k⟩ := c.exists_isCompl v
    exact ⟨u,openSub_eq_closedSub k.symm⟩
  rintro ⟨u,rfl⟩
  exact ⟨_,openSub_isCompl_closedSub _⟩

end SigmaSublocale

namespace SigmaValuation
variable {X : Type*} [SigmaFrame X] (μ : SigmaValuation X) (c : ComplementedLattice X)

include c in
theorem null_open_iff (p : μ.nullPieces) :
    LocallyComplemented p ↔ ∃ u ∈ μ.zeroIdeal, openSub u = p.val := by
  obtain ⟨u,k,l⟩ := μ.boolean_null_bound c p.property
  let z : μ.nullPieces := ⟨_,(μ.outerSub_openSub u).trans k⟩
  rw [locally_iff μ.nullPieces_lower p ⟨z,l,_,openSub_isCompl_closedSub u⟩,
    SigmaSublocale.boolean_open c]
  exact ⟨fun ⟨v,e⟩ => ⟨v,((μ.outerSub_openSub v).symm.trans
    (congrArg μ.outerSub e)).trans p.property,e⟩,fun ⟨v,_,e⟩ => ⟨v,e⟩⟩

def recoverNullOpens (c : ComplementedLattice X) :
    ↥(μ.zeroIdeal : Set X) ≃o {p : μ.nullPieces // LocallyComplemented p} :=
  OrderIso.ofSurjective (f := {
    toFun u :=
      let p : μ.nullPieces := ⟨openSub u.val,(μ.outerSub_openSub _).trans u.property⟩
      ⟨p,(μ.null_open_iff c p).mpr ⟨_,u.property,rfl⟩⟩
    inj' := fun _ _ e => Subtype.ext (le_antisymm
      (SigmaSublocale.openSub_le_openSub_iff.mp e.le)
      (SigmaSublocale.openSub_le_openSub_iff.mp e.ge))
    map_rel_iff' := SigmaSublocale.openSub_le_openSub_iff }) (by
      rintro ⟨p,h⟩
      obtain ⟨v,l,e⟩ := (μ.null_open_iff c p).mp h
      exact ⟨⟨_,l⟩,Subtype.ext (Subtype.ext e)⟩)

end SigmaValuation
end
