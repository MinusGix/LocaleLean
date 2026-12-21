/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.SurvivorOrder
import LocaleLean.Integration.ChangePrices

/-! # Complete recognition of the surviving exact exceptions

The three order requirements and one selection requirement in
Order.Survival are necessary and sufficient. They can always be
realized in a clopen-generated logic, preserving all old prices if
the source law is finite. Faithfulness of the new law is not asserted.
-/

open LocaleLean.Integration Order SigmaSublocale SigmaCompleteLattice
noncomputable section
namespace SigmaValuation
universe u
variable {X : Type u} [SigmaFrame X] {μ : SigmaValuation X}
local notation "Q" => (μ.exactPieces)
local notation "L" => SigmaSublocale X
namespace ExactChange
variable (fit : IsFitted X) {S : Set μ.exactPieces} (h : Survival S)


include h in
theorem sufficient : TestCongruence (SameTests S) := by
  apply h.congruence
  intro a b c l x m k
  let u := cut a (includeTest x)
  let v := cut b (includeTest x)
  have e : IsLUB {u,v} x := by
    apply (exact_lub _ _ _).mpr
    change x.val.val = x.val.val ⊓ a.val.val ⊔ x.val.val ⊓ b.val.val
    rw [← inf_sup_left,← (exact_lub _ _ _).mp l]
    exact (inf_eq_left.mpr k).symm
  rcases h.prime _ _ _ e m with r|r
  · exact ⟨u,r,inf_le_left (α := L),Or.inl (inf_le_right (α := L))⟩
  exact ⟨v,r,inf_le_left (α := L),Or.inr (inf_le_right (α := L))⟩

include h in
theorem realizes :
    survivors μ (pullback (change fit (SameTests S))) = S := by
  ext p
  let b := change fit (SameTests S)
  have e : pullback b p.val.val = ⊥ ↔ p ∉ S :=
    (iff_of_eq (congrArg (pullback b p.val.val = ·) (pullback_bot b).symm)).trans
      ((change_iff (sufficient h) fit p (zero μ)).trans (h.bottom_iff (bottom μ)))
  exact (not_congr e).trans not_not

include fit in
theorem survival_iff (S : Set μ.exactPieces) :
    Survival S ↔ ∃ (Y : Type u) (_ : SigmaFrame Y) (_ : ClopenGenerated Y)
      (b : X →σ Y), survivors μ (pullback b) = S := by
  constructor
  · exact fun k => ⟨_,inferInstance,Delta.clopen_quotient fit (extend (SameTests S)),_,
      realizes fit k⟩
  rintro ⟨Y,_,_,b,rfl⟩
  exact necessary fit (coframe_pullback b) μ

include fit in
theorem priced_iff [IsFiniteValuation μ] (S : Set μ.exactPieces) :
    Survival S ↔ ∃ (Y : Type u) (_ : SigmaFrame Y) (_ : ClopenGenerated Y)
      (b : X →σ Y) (ν : SigmaValuation Y) (_ : IsFiniteValuation ν),
      survivors μ (pullback b) = S ∧ (∀ u, ν (b u) = μ u) ∧
      ∀ A : L, ν.outerSub (pullback b A) = μ.outerSub A := by
  constructor
  · intro k
    let R := SameTests S
    exact ⟨_,inferInstance,Delta.clopen_quotient fit (extend R),change fit R,law fit R,
      inferInstance,realizes fit k,on_opens fit,on_regions fit⟩
  rintro ⟨Y,_,_,b,_,_,rfl,_⟩
  exact necessary fit (coframe_pullback b) μ

end ExactChange
end SigmaValuation
end
