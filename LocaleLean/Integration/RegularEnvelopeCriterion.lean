/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.RareAtoms

/-! # A countable chain test for regularity

Within a countable meet of regular regions, the existence of
envelopes for its internally rare parts is equivalent to regularity.
It is also equivalent to the countable chain condition on the
complemented regions of its own lattice, and to existence of a
faithful finite law. This includes logics with atoms.
-/

open Order SigmaCompleteLattice SigmaValuation SigmaSublocale LocaleLean.Integration
open scoped ENNReal
noncomputable section
namespace SigmaValuation.RegularAvoidance
variable {X : Type*} [SigmaFrame X] {μ : SigmaValuation X} [μ.IsFiniteValuation]
  (f : Random.IsFaithful μ) (g : ClopenGenerated X)
  (a : ∀ Y : SigmaSublocale X, ¬ IsAtom Y) (b : SigmaFrame.HasCountableBasis X)
local notation "L" => SigmaSublocale X
local notation "D" => (fun u : X => clearCongr (SigmaIdeal.principal u))


variable {Y : SigmaSublocale X} (r : RegularMeet ℕ Y)

theorem envelope_iff_ccc (Y : L) :
    RareEnvelopes (Set.Iic Y) ↔ ComplementedCCC (SigmaSublocale Y.Quotient) := by
  rw [ccc_regions]
  exact ⟨fun h => h.map (comapOrderIso Y).symm,fun h => h.map (comapOrderIso Y)⟩

include f g b r

theorem regular_of_envelopes (h : RareEnvelopes (Set.Iic Y)) : ￢￢Y = Y := by
  apply le_antisymm hnot_hnot_le
  have q : SupSet.sSup (rareParts Y) ≤ ￢￢Y := by
    apply _root_.sSup_le
    intro A t
    let x : Set.Iic Y := ⟨A,t.1⟩
    obtain ⟨B,l,d,w⟩ := h x ((rareAt_iic x).mpr t.2)
    exact (show A ≤ B.val from l).trans (rare_test_le f g b r
      ⟨(rareAt_iic B).mp d,(tests_iic B).mpr w⟩)
  exact (rare_and_atoms f g b r).le.trans (sup_le q
    (_root_.sSup_le fun _ m => (double_le_iff (atom_complemented f g m.1)).mpr m.2))

theorem ccc_iff_regular : ComplementedCCC (SigmaSublocale Y.Quotient) ↔ ￢￢Y = Y := by
  refine ⟨fun h => regular_of_envelopes f g b r ((envelope_iff_ccc Y).mpr h),fun h => ?_⟩
  have i := Conditioning.fitted_of_clopens g
  have w := (Random.onSublocale_faithful_iff μ i Y f).mpr (noRareFactor_regular h)
  exact FiniteLaw.complemented_ccc (μ := ⟨Random.onSublocale μ i Y,inferInstance⟩) w

theorem envelopes_iff_regular : RareEnvelopes (Set.Iic Y) ↔ ￢￢Y = Y :=
  (envelope_iff_ccc Y).trans (ccc_iff_regular f g b r)

theorem ccc_iff_faithful :
    ComplementedCCC (SigmaSublocale Y.Quotient) ↔
      ∃ ν : SigmaValuation Y.Quotient, ν.IsFiniteValuation ∧ Random.IsFaithful ν := by
  rw [ccc_iff_regular f g b r,
    Random.faithful_exists_iff μ (Conditioning.fitted_of_clopens g) Y f,
    noRareFactor_iff_double (basis_regions X)]

theorem rare_antichain (z : μ.outerSub Y = 0) (n : Y ≠ ⊥) :
    ∃ S : Set (SigmaSublocale Y.Quotient), (∀ B ∈ S, IsComplemented B) ∧
      S.Pairwise Disjoint ∧ ¬ S.Countable := by
  have m : ¬ ComplementedCCC (SigmaSublocale Y.Quotient) := by
    intro h
    apply n
    exact ((ccc_iff_regular f g b r).mp h).symm.trans
      (rare_iff_double.mp ((Random.null_iff_rare μ
        (Conditioning.fitted_of_clopens g) f Y).mp z))
  by_contra! k
  exact m k

end SigmaValuation.RegularAvoidance
end
