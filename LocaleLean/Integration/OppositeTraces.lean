/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.ActualEvents
import LocaleLean.Integration.DisjointLaws
import LocaleLean.Integration.NullTwins

/-! # The same null order with opposite trace defects

In the almost-open space null traces distinguish all regions but omit
an ideal. In the disjoint sum of its random quotient and the actual
Borel logic every ideal occurs but distinct regions have equal traces.
Both laws are probabilities on fitted σ-frames, with null pieces
joining to top. The two ambient lattices differ even without markings.
-/

namespace CantorSpace.AlmostCoin.Separated
open LocaleLean.Integration SigmaSublocale SigmaValuation Order Random
noncomputable section

abbrev random := quotientValuation price fit
abbrev actual := ActualEvents.law cantorMeasure
abbrev Space := SumOpens R.Quotient (ActualEvents.Events cantorMeasure)
abbrev law : SigmaValuation Space := SumOpens.mix random actual
abbrev trace := BoundedJoinIdeal.trace law.nullPieces_lower

theorem fitted : IsFitted Space :=
  SumOpens.fitted (Conditioning.fitted_quotient fit R) (ActualEvents.fit _)

theorem total_mass : law ⊤ = 1 := IsProbabilityValuation.measure_top

def randomIso : ↥random.nullPieces ≃o ↥(price.nullBelow R) :=
  price.nullBelowIso R (fun _ _ h => measure_eq_of_ran_rel price fit h)

/-- Same abstract input even though the two representations behave oppositely. -/
def same : Piece ≃o ↥law.nullPieces :=
  factorization.symm.trans (((randomIso.prodCongr (ActualEvents.nullIso cantorMeasure)).symm).trans
    (SumOpens.pieces random actual))

theorem random_cover : SupSet.sSup random.nullPieces = ⊤ :=
  top_unique (((price.nullDetects_iff_ran fit).mp detects).le
    (Conditioning.fitted_quotient fit R) fun _ _ h => _root_.le_sSup h)

theorem cover : SupSet.sSup law.nullPieces = ⊤ :=
  (SumOpens.null_cover_iff random actual).mpr
    ⟨random_cover,ActualEvents.cover _ cantorMeasure_singleton⟩

theorem surjective : Function.Surjective trace := by
  apply (SumOpens.trace_surjective_iff random actual).mpr
  exact ⟨(quotientValuation_faithful price fit).generated.surject _
    random.nullPieces_lower random.nullPieces_closed,ActualEvents.surjective _⟩

theorem not_injective : ¬ Function.Injective trace := by
  have pos : actual ⊤ ≠ 0 := (IsProbabilityValuation.measure_top (μ := actual)).trans_ne one_ne_zero
  exact fun h => ActualEvents.not_injective _ cantorMeasure_singleton pos
    (((SumOpens.trace_injective_iff random actual).mp h).2)

/-- The two traces have opposite defects, with the same ideal lattice. -/
theorem opposite :
    Function.Injective (BoundedJoinIdeal.trace price.nullPieces_lower) ∧
    ¬ Function.Surjective (BoundedJoinIdeal.trace price.nullPieces_lower) ∧
    Function.Surjective trace ∧ ¬ Function.Injective trace :=
  ⟨injective,not_surjective,surjective,not_injective⟩

/-- The atoms of the disjoint sum cannot see its pointless component. -/
theorem different : ¬ Nonempty (Region ≃o SigmaSublocale Space) := by
  rintro ⟨e⟩
  let g := e.trans SumOpens.regions.symm
  have le : (⊤ : Region) ≤ g.symm (⊥,⊤) := by
    rw [← AlmostOpen.point_join cantorMeasure]
    apply _root_.sSup_le
    rintro _ ⟨x,rfl⟩
    apply g.le_symm_apply.mpr
    let p := g (SigmaSublocale.kernel (AlmostOpen.eval cantorMeasure x))
    have atom : IsAtom p := (g.isAtom_iff _).mpr (Point.kernel_atom _)
    suffices h : p.1 = ⊥ from ⟨h.le,le_top⟩
    by_contra ne
    apply no_atom_of_coin_map reports p.1
    refine ⟨ne,fun y lt => ?_⟩
    have sub : (y,p.2) < p :=
      lt_of_le_not_ge ⟨lt.le,le_rfl⟩ (fun h => lt.not_ge h.1)
    exact congrArg Prod.fst (atom.lt_iff.mp sub)
  rw [g.le_symm_apply,g.map_top] at le
  have bot : (⊤ : SigmaSublocale R.Quotient) = ⊥ := bot_unique le.1
  have h := congrArg random.outerSub bot
  rw [random.outerSub_top,random.outerSub_bot,IsProbabilityValuation.measure_top] at h
  exact one_ne_zero h

end
end CantorSpace.AlmostCoin.Separated
