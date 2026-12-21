/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.PartitionCardinals
import LocaleLean.Integration.TwoExtremeLaws

/-! # Two positive atoms with all labels nonisolated

In the equal mixture the zero order forgets the sizes of the blocks.
All point atoms, including both charged ones, have explicit prices.
-/

noncomputable section
open ProbabilityLaw NullMixtures Order AtomFamily SigmaValuation.FiniteLaw
open scoped ENNReal
namespace CountableRemainder.PartitionEvents
variable {α β : Type*} (u : α → Bool)

def balanced : ProbabilityLaw (Logic u) :=
  mix (atPoint (added u false)) (atPoint (added u true))

theorem midpoint : ∃ p q, Extreme mix p ∧ Extreme mix q ∧ p ≠ q ∧ balanced u = mix p q :=
  ⟨_,_,dirac_extreme _,dirac_extreme _,fun k =>
    Bool.false_ne_true (injective u (atPoint_injective k)),rfl⟩

theorem ordinary_zeros : (balanced u).val.nullPieces = zeros (point u) := by
  rw [same_if_fitted (fitted u)]
  refine Set.ext fun A => (mixed_zeros _ _ _).trans ⟨fun h i => ?_,fun h => ⟨h _,h _⟩⟩
  cases i
  · exact h.1
  exact h.2

theorem boolean_zeros : (balanced u).booleanZeros = zeros (point u) :=
  (same_if_fitted (fitted u) (balanced u)).symm.trans (ordinary_zeros u)

def nulls : Small α ≃o ↥(balanced u).val.nullPieces :=
  (pieces u).trans (Set.orderIsoOfEq _ _ (ordinary_zeros u).symm)

theorem total : sSup (balanced u).val.nullPieces = ⊤ ↔ Large u := by
  rw [ordinary_zeros,cover_iff]

theorem old_mass (x) : (balanced u).val.outerSub (oldPoint u x) = 0 :=
  (show oldPoint u x ∈ (balanced u).val.nullPieces from by
    rw [ordinary_zeros]
    exact test_zero u (one x))

theorem new_mass (i) : (balanced u).val.outerSub (point u i) = 2⁻¹ := by
  have k (j) : (atPoint (added u j)).finite.price (point u i) =
      if j = i then 1 else 0 := by
    change (pointLaw _).price _ = _
    rw [point_price]
    split
    next l => rw [ite_eq_left ((index_iff (single u) i j).mp l)]
    next n => rw [ite_eq_right (mt (index_iff (single u) i j).mpr n)]
  change (balanced u).finite.val.outerSub _ = _
  rw [(balanced u).finite.ordinary_iff.mpr ((balanced u).val.approximate_of_fitted
    (fitted u)),balanced,price_mix,k,k]
  cases i <;> simp

theorem positive {A : Region u} (a : IsAtom A) :
    (balanced u).val.outerSub A ≠ 0 ↔ ∃ i, point u i = A := by
  refine ⟨fun k => (atom_cases u a).resolve_left ?_,?_⟩
  · rintro ⟨x,rfl⟩
    exact k (old_mass u x)
  rintro ⟨i,rfl⟩
  rw [new_mass]
  simp

theorem uncomplemented (h : Large u) {A : Region u} (a : IsAtom A) :
    (balanced u).val.outerSub A ≠ 0 ↔ ¬ IsComplemented A :=
  (positive u a).trans ((is_new u h).trans (and_iff_right a))

end CountableRemainder.PartitionEvents
end
