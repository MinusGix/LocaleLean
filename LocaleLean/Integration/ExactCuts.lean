/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.RareAtoms

/-! # Exact parts inside a null intersection

Every countably testable part of a null countable regular intersection
is the join of the cuts by ambient complemented elements which it
contains. In the internal region order it is therefore regular.
-/

open Order SigmaSublocale LocaleLean.Integration
namespace SigmaValuation.RegularAvoidance
variable {X : Type*} [SigmaFrame X] {μ : SigmaValuation X} [μ.IsFiniteValuation]
  (f : Random.IsFaithful μ) (g : ClopenGenerated X) (b : SigmaFrame.HasCountableBasis X)
  {Y A : SigmaSublocale X} (r : RegularMeet ℕ Y) (z : μ.outerSub Y = 0)
local notation "L" => SigmaSublocale X
include f g b r z

theorem exact_cut (a : RelativeTests A Y) (n : A ≠ ⊥) : ContainsCut A Y :=
  Classical.byContradiction fun h => n (rare_test_empty f g b r z
    ((rareAt_iff_noCut (basis_regions X)).mpr h) a)

theorem exact_generated (a : RelativeTests A Y) :
    A = ⨆ C : L, ⨆ _ : IsComplemented C, ⨆ _ : Y ⊓ C ≤ A, Y ⊓ C := by
  refine le_antisymm ((basis_regions X) _ _ ?_) (_root_.iSup_le fun _ =>
    _root_.iSup_le fun _ => _root_.iSup_le fun l => l)
  rintro V ⟨D,h⟩ k
  apply h.le_left_iff.mpr
  rw [disjoint_iff]
  by_contra n
  obtain ⟨C,c,l,m⟩ := exact_cut f g b r z (a.cut ⟨_,h.symm⟩) n
  apply m
  refine bot_unique (h.disjoint (le_trans ?_ k) (l.trans inf_le_right))
  exact le_iSup₂_of_le C c (le_iSup_of_le (l.trans inf_le_left) le_rfl)

theorem exact_regular (a : RelativeTests A Y) : Y \ (Y \ A) = A := by
  apply le_antisymm
  · apply sdiff_le_iff.mpr
    rw [sdiff_sup_cancel a.le]
  refine (exact_generated f g b r z a).le.trans ?_
  apply _root_.iSup_le
  intro C
  apply _root_.iSup_le
  rintro ⟨D,h⟩
  apply _root_.iSup_le
  intro l
  apply h.le_sup_right_iff_inf_left_le.mp
  have k : Y \ A ≤ D := sdiff_le_iff.mpr (h.le_sup_right_iff_inf_left_le.mpr l)
  rw [sup_comm]
  exact (sdiff_le_iff.mp (le_refl (Y \ (Y \ A)))).trans (sup_le_sup k le_rfl)

omit z in
theorem null_iff_exact_regular (a : ∀ Z : L, ¬ IsAtom Z) :
    μ.outerSub Y = 0 ↔ ∀ T, RelativeTests T Y → Y \ (Y \ T) = T := by
  refine ⟨fun w _ t => exact_regular f g b r w t,fun h =>
    (null_iff_no_rare_tests f g a b r).mpr ?_⟩
  intro T k t
  have e : Y \ T = Y := le_antisymm sdiff_le (k _ (sdiff_le_iff.mp le_rfl))
  rw [← h T t,e,sdiff_self]

end SigmaValuation.RegularAvoidance
