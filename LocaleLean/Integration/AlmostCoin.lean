/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.AlmostOpen
import LocaleLean.Integration.BooleanCoin
import LocaleLean.SigmaSublocale.IdealLattice

/-! # A null-generated, fitted probability space with unrealizable ideals

Take Borel sets of fair-coin streams equal almost everywhere to opens,
keeping distinct sets distinct. The random quotient still has a countable
basis and no points. Every region is a join of its null pieces. Pieces
bounded by null opens form a proper intrinsic ideal whose join is top.
-/

open SigmaSublocale SigmaCompleteLattice

namespace CantorSpace.AlmostCoin
open LocaleLean.Integration AlmostOpen NoAlarm Random Order
noncomputable section

abbrev Stream := ℕ → Bool
abbrev Tests := AlmostOpen cantorMeasure
abbrev price := law cantorMeasure
abbrev Region := SigmaSublocale Tests
abbrev Piece := ↥price.nullPieces
abbrev R := ran price

theorem fit : IsFitted Tests := fitted _ cantor_clopen_cover

theorem total : price ⊤ = 1 := SigmaValuation.IsProbabilityValuation.measure_top

theorem mass_incl (U : TopologicalSpace.Opens Stream) :
    price (incl cantorMeasure U) = cantorValuation U := rfl

/-- The new tests induce precisely the old random opens after reduction. -/
def reports : RandomOpens →σ R.Quotient :=
  mapReports opens_isFitted fit (incl cantorMeasure) mass_incl

theorem reports_bijective : Function.Bijective reports := by
  refine ⟨mapReports_injective opens_isFitted fit _ mass_incl, fun y => ?_⟩
  induction y using SigmaSublocale.Quotient.inductionOn
  rename_i A
  obtain ⟨U, h⟩ := A.property.2
  exact ⟨randomMap U, SigmaSublocale.Quotient.mk_eq_mk.mpr ((ran_iff _ fit _ _).mpr h.symm)⟩

theorem detects : price.NullDetects := by
  rw [price.nullDetects_iff_ran fit]
  have b := NullPieces.random_basis.image reports reports_bijective.surjective
  have fy := Conditioning.fitted_quotient fit R
  apply SigmaValuation.nullDetects_of_cover _ b.generated
  exact ((quotientValuation price fit).null_cover_iff_atoms b fy).mpr fun Z atom =>
    (no_atom_of_coin_map reports Z atom).elim

theorem generated (A : Region) :
    SupSet.sSup {N | price.outerSub N = 0 ∧ N ≤ A} = A := detects.join fit A

theorem injective : Function.Injective (BoundedJoinIdeal.trace price.nullPieces_lower) :=
  (price.nullDetects_iff_injective fit).mp detects

/-- The specific counterexample to realization. -/
def missing : BoundedJoinIdeal Piece := price.nullOpenIdeal (local_envelope _)

theorem missing_join : missing.realize = ⊤ := by
  apply top_unique
  refine (null_open_cover cantorMeasure cantorMeasure_singleton).ge.trans
    (_root_.sSup_le_sSup ?_)
  exact fun N h => ⟨⟨N, price.inNullOpen_null h⟩, h, rfl⟩

theorem not_realized : ¬ ∃ A, BoundedJoinIdeal.trace price.nullPieces_lower A = missing :=
  price.nullOpenIdeal_not_realized fit (local_envelope _)
    (null_open_cover _ cantorMeasure_singleton) detects (total.trans_ne one_ne_zero)

theorem not_surjective :
    ¬ Function.Surjective (BoundedJoinIdeal.trace price.nullPieces_lower) :=
  fun h => not_realized (h missing)

/-- No alternative isomorphism can repair realization while still
sending each original piece to its principal ideal. -/
theorem no_marked_iso : ¬ ∃ e : Region ≃o BoundedJoinIdeal Piece,
    ∀ p : Piece, e p.val = BoundedJoinIdeal.principal p := by
  rintro ⟨e, mark⟩
  refine not_realized ⟨e.symm missing, ?_⟩
  apply Subtype.ext
  ext p
  change p.val ≤ e.symm missing ↔ _
  rw [e.le_symm_apply, mark, BoundedJoinIdeal.principal_le_iff]

theorem no_countable_basis : ¬ SigmaFrame.HasCountableBasis Tests := by
  intro b
  exact not_surjective (b.generated.surject _ price.nullPieces_lower price.nullPieces_closed)

end
end CantorSpace.AlmostCoin
