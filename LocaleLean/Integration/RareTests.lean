/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.RareReconstruction
import LocaleLean.Integration.NullSupersets

/-! # The exact internally rare pieces detect the regular kernel

For a countable meet of regular regions, take those parts that
are both rare and countably testable in the lower interval. Their
join in that interval is the regular kernel computed in the
ambient lattice. In particular the join detects ambient nullity.
-/

open Order
namespace Order
variable {L : Type*} [Coframe L] {A B C Y T : L} {ι κ : Type*}

def rareTests (Y : L) : Set L := {A | RareAt Y A ∧ RelativeTests A Y}

theorem RelativeTests.restrict (t : RelativeTests A Y) (C : L) :
    RelativeTests (A ⊓ C) (Y ⊓ C) := by
  obtain ⟨U,h,rfl⟩ := t
  exact ⟨U,h,inf_right_comm _ _ _⟩

theorem rareAt_of_regular (r : ￢￢Y = Y) (t : IsRare T) : RareAt Y T := by
  intro U l
  refine r.ge.trans (hnot_le_iff_codisjoint_right.mpr (codisjoint_iff.mpr (top_unique ?_)))
  apply t
  rw [sup_comm (￢Y),← sup_assoc]
  exact (sup_hnot_self Y).ge.trans (sup_le_sup l le_rfl)

theorem rareAt_of_le_double (l : T ≤ ￢￢Y) (t : IsRare T) : RareAt Y T := by
  intro U k
  have d : ￢￢Y ≤ U := rareAt_of_regular (hnot_hnot_hnot _) t U (hnot_hnot_le.trans k)
  exact k.trans (sup_le (l.trans d) le_rfl)

theorem rareAt_on_double (b : ComplementedBasis L) (l : A ≤ Y) :
    RareAt Y (A ⊓ ￢￢Y) ↔ IsRare A := by
  refine ⟨fun h => b.rare_iff.mpr ?_,fun t =>
    rareAt_of_le_double inf_le_right (fun _ k => t _ (k.trans (sup_le_sup inf_le_left le_rfl)))⟩
  intro C u c
  exact b.rare_iff.mp (h.rare_of_le b (inf_le_left.trans l)) _
    (le_inf u ((double_le_iff c).mpr (u.trans l))) c

end Order

open Order SigmaCompleteLattice SigmaValuation SigmaSublocale LocaleLean.Integration
open scoped ENNReal
noncomputable section
namespace SigmaValuation.RegularAvoidance
variable {X : Type*} [SigmaFrame X] {μ : SigmaValuation X} [μ.IsFiniteValuation]
  (f : Random.IsFaithful μ) (g : ClopenGenerated X)
  (a : ∀ Y : SigmaSublocale X, ¬ IsAtom Y) (b : SigmaFrame.HasCountableBasis X)
local notation "L" => SigmaSublocale X
local notation "D" => (fun u : X => clearCongr (SigmaIdeal.principal u))


variable {Y A : SigmaSublocale X} (r : RegularMeet ℕ Y)
include f g b r

theorem rare_test_le (h : A ∈ rareTests Y) : A ≤ ￢￢Y := by
  have i := Conditioning.fitted_of_clopens g
  apply basis_regions
  rintro V ⟨W,k⟩ l
  refine k.le_left_iff.mpr (disjoint_iff.mpr ?_)
  have c : IsComplemented W := ⟨_,k.symm⟩
  exact rare_test_empty f g b (r.cut c)
    ((Random.null_iff_rare μ i f _).mpr (cut_rare (basis_regions X) l k))
    ((h.1.cut (basis_regions X) c).down inf_le_left) (h.2.restrict W)

include a

theorem rareTest_join : SupSet.sSup (rareTests Y) = ￢￢Y := by
  have i := Conditioning.fitted_of_clopens g
  have det := μ.nullDetects_of_cover b.generated (UpperRecovery.cover μ g a b)
  refine le_antisymm (_root_.sSup_le fun _ h => rare_test_le f g b r h) ?_
  rw [(basis_regions X).double]
  apply _root_.sSup_le
  rintro C ⟨c,l⟩
  apply det.le i
  intro N n z
  obtain ⟨q,p,d⟩ := null_gdelta_envelope μ ⟨N,z⟩
  have e : q.val ⊓ C ≤ ￢￢Y := inf_le_right.trans ((double_le_iff c).mpr l)
  have t := (Random.null_iff_rare μ i f (q.val ⊓ C)).mp
    (μ.nullPieces_lower inf_le_left q.property)
  have w := (relative_iff_gdelta i).mpr
    (show ∃ G, IsGDelta G ∧ q.val ⊓ C = Y ⊓ G from
      ⟨_,d.cut i c,(inf_eq_right.mpr (e.trans hnot_hnot_le)).symm⟩)
  exact (le_inf (show N ≤ q.val from p) n).trans (_root_.le_sSup
    (show q.val ⊓ C ∈ rareTests Y from ⟨rareAt_of_le_double e t,w⟩))

theorem null_iff_no_rare_tests :
    μ.outerSub Y = 0 ↔ ∀ A, RareAt Y A → RelativeTests A Y → A = ⊥ := by
  rw [Random.null_iff_rare μ (Conditioning.fitted_of_clopens g) f,rare_iff_double,
    ← rareTest_join f g a b r]
  exact ⟨fun e A t l => bot_unique ((_root_.le_sSup
      (show A ∈ rareTests Y from ⟨t,l⟩)).trans e.le),
    fun h => bot_unique (_root_.sSup_le fun A m => (h A m.1 m.2).le)⟩

theorem null_below_iff (l : A ≤ Y) :
    μ.outerSub A = 0 ↔ RareAt Y (A ⊓ SupSet.sSup (rareTests Y)) := by
  rw [rareTest_join f g a b r,rareAt_on_double (basis_regions X) l]
  exact Random.null_iff_rare μ (Conditioning.fitted_of_clopens g) f A

end SigmaValuation.RegularAvoidance
end
