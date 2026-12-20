/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.Doubled

/-! # Nonisomorphic countably based logics with the same measured lattice

Glue two copies of the random coin logic along the dense proper rare-block
alarm. The averaged law is faithful. A complementary pair of regions has
two coin copies as its factors, but the whole observable logic is nonregular.
-/

open SigmaSublocale SigmaValuation LocaleLean.Integration
namespace CantorSpace.NullPieces
open NoAlarm
local notation "L" => SigmaSublocale RandomOpens

/-- Whenever a fitted space with a faithful probability law has this
sublocale lattice, a lattice isomorphism can be chosen to respect all prices. -/
theorem match_law {Y : Type*} [SigmaFrame Y] (ν : SigmaValuation Y)
    [ν.IsProbabilityValuation] (fy : IsFitted Y) (faith : Random.IsFaithful ν)
    (g : L ≃o SigmaSublocale Y) :
    ∃ e : L ≃o SigmaSublocale Y, ∀ A, ν.outerSub (e A) = randomValuation.outerSub A := by
  have h := (ν.along_faithful_iff fy g random_fitted).mpr faith
  obtain ⟨f, price⟩ := faithful_law_orbit _ h
  refine ⟨f.sublocales.trans g,
    (ν.outer_agree_iff fy _ random_fitted randomValuation).mpr ?_⟩
  intro u
  rw [OrderIso.trans_apply, OrderIso.sublocales_open]
  exact (price u).symm

end CantorSpace.NullPieces

namespace CantorSpace.DoubleCoin
open NoAlarm NullPieces Doubled
noncomputable section

abbrev Tests := Doubled alarm
abbrev price : SigmaValuation Tests := Doubled.law alarm randomValuation
abbrev Region := SigmaSublocale Tests
abbrev A := openSub (side alarm)
abbrev B := closedSub (side alarm)
local notation "L" => SigmaSublocale RandomOpens

theorem proper : alarm ≠ ⊤ := fun h => no_complement ⟨⊥, h ▸ isCompl_top_bot⟩

theorem dense (v : RandomOpens) (e : v ⊓ alarm = ⊥) : v = ⊥ :=
  RareBlocks.dense_tail 2 v ((inf_comm _ _).trans e)

theorem total : price ⊤ = 1 := IsProbabilityValuation.measure_top

theorem strict : Random.IsFaithful price := faithful alarm randomValuation_faithful

theorem fit : IsFitted Tests :=
  fitted alarm randomValuation_faithful random_clopen_cover

theorem countable : SigmaFrame.HasCountableBasis Tests := basis alarm random_basis

theorem nonregular : ¬ IsRegularσFrame Tests := not_regular alarm dense proper

theorem not_isomorphic : ¬ Nonempty (RandomOpens ≃o Tests) := by
  rintro ⟨e⟩
  have g := ClopenGenerated.map random_clopen_cover e.toSigmaFrameHom e.surjective
  apply nonregular
  constructor
  intro a
  obtain ⟨f, h⟩ := g a
  refine ⟨fun i => (f i).elt, fun i => ⟨(f i).compl, (f i).isCompl'.inf_eq_bot,
    top_unique ((f i).isCompl'.sup_eq_top.ge.trans (sup_le_sup_right ?_ _))⟩, h.symm⟩
  exact (SigmaCompleteLattice.le_σSup (fun j => (f j).elt) i).trans h.le

theorem no_atoms (Z : Region) : ¬ IsAtom Z := no_atom_of_coin_map (diag alarm) Z

theorem null_cover : SupSet.sSup price.nullPieces = ⊤ :=
  (price.null_cover_iff_atoms countable fit).mpr (fun Z h => (no_atoms Z h).elim)

theorem generated (Z : Region) :
    SupSet.sSup {N | price.outerSub N = 0 ∧ N ≤ Z} = Z :=
  (price.nullDetects_of_cover countable.generated null_cover).join fit Z

/-- The two factors of the nonregular presentation are regular copies. -/
theorem factors : Nonempty (RandomOpens ≃o A.Quotient) ∧
    Nonempty (RandomOpens ≃o B.Quotient) := by
  have atoms (Z : Region) := no_atom_of_coin_map
    ((SigmaSublocale.Quotient.mkHom Z).comp (diag alarm))
  have c := openSub_isCompl_closedSub (side alarm)
  exact ⟨(normalized_copy fit strict A (open_ne alarm)
    (Order.noRareFactor_of_complemented ⟨_, c⟩) countable
    (open_generated alarm random_clopen_cover) (atoms A)).nonempty,
    (normalized_copy fit strict B (closed_ne alarm proper)
    (Order.noRareFactor_of_complemented ⟨_, c.symm⟩) countable
    (closed_generated alarm random_clopen_cover) (atoms B)).nonempty⟩

/-- The outer price of every sublocale, including every null test, agrees. -/
theorem measured_lattice :
    ∃ e : L ≃o Region, ∀ Z, price.outerSub (e Z) = randomValuation.outerSub Z := by
  obtain ⟨⟨f⟩, ⟨g⟩⟩ := factors
  obtain ⟨s⟩ := square
  exact match_law price fit strict (s.trans ((f.sublocales.prodCongr g.sublocales).trans
    (SigmaSublocale.splitAt (openSub_isCompl_closedSub (side alarm))).symm))

theorem same_null_order : Nonempty (Piece ≃o ↥price.nullPieces) := by
  obtain ⟨e, _⟩ := measured_lattice
  exact ⟨Random.nullOrderIso _ _ random_fitted fit e (by
    rw [(Random.ran_eq_top_iff _ random_fitted).mpr randomValuation_faithful,
      e.map_top, (Random.ran_eq_top_iff _ fit).mpr strict])⟩

end
end CantorSpace.DoubleCoin
