/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.MatchingTests
import LocaleLean.Integration.BooleanCoin
import LocaleLean.Integration.NullObservables
import LocaleLean.Measure.LawTransport

/-! # Uniqueness of the measured logic within the countable clopen class

An alternative presentation of the random-coin sublocale lattice is
automatically pointless. The transported law is faithful. A countable
clopen basis then suffices to recover the measured logic up to isomorphism.
In particular marking every outer mass removes no unlabeled families.
-/

namespace CantorSpace.NullPieces
open SigmaSublocale SigmaValuation LocaleLean.Integration NoAlarm Order Observable
noncomputable section
local notation "X" => RandomOpens
local notation "L" => SigmaSublocale X
local notation "B" => BoundedJoinIdeal Piece

theorem no_atoms (A : L) : ¬ IsAtom A := no_atom_of_coin_map SigmaFrameHom.id A

/-- In particular, the fair law can be changed to any faithful probability
law by a change of observable coordinates. -/
theorem faithful_law_orbit (ν : SigmaValuation X) [IsProbabilityValuation ν]
    (h : Random.IsFaithful ν) :
    ∃ f : X ≃o X, ∀ u, randomValuation u = ν (f u) :=
  ClopenCuts.classification randomValuation_faithful h
    (by rw [IsProbabilityValuation.measure_top, IsProbabilityValuation.measure_top])
    no_atoms no_atoms random_basis random_basis random_clopen_cover random_clopen_cover

variable {Y : Type*} [SigmaFrame Y]
  (basis : SigmaFrame.HasCountableBasis Y) (gen : ClopenGenerated Y)

include basis gen in
/-- No faithfulness or pointlessness assumptions on the new presentation. -/
theorem change_of_coordinates (g : SigmaSublocale Y ≃o L) :
    ∃ f : X ≃o Y, ∀ u, randomValuation u = randomValuation.outerSub (g (openSub (f u))) := by
  have fy := Conditioning.fitted_of_clopens gen
  let ν := randomValuation.along random_fitted g
  have faith : Random.IsFaithful ν :=
    (randomValuation.along_faithful_iff random_fitted g fy).mpr randomValuation_faithful
  have atoms (A : SigmaSublocale Y) : ¬ IsAtom A :=
    fun h => no_atoms _ ((g.isAtom_iff A).mpr h)
  exact ClopenCuts.classification randomValuation_faithful faith
    (randomValuation.along_top random_fitted g).symm no_atoms atoms
    random_basis basis random_clopen_cover gen

/-- A restriction expressed using the named coin law. -/
def PreservesMass (e : Piece ≃o Piece) : Prop :=
  ∀ A, randomValuation.outerSub (extend e A) = randomValuation.outerSub A

include basis gen in
/-- The proposed logic may have any type. All passing candidates can be
labeled by the random opens using a mass-preserving symmetry. -/
theorem classification (t : Y → B) :
    PieceTests t ↔ ∃ (f : X ≃o Y) (e : Piece ≃o Piece), PreservesMass e ∧
      ∀ u, BoundedJoinIdeal.congr e (observed u) = t (f u) := by
  have fy := Conditioning.fitted_of_clopens gen
  constructor
  · intro h
    let g := (h.presentation piece_lubs basis.principalIdeals).iso fy
    let k := g.trans reconstruction.symm
    obtain ⟨f, price⟩ := change_of_coordinates basis gen k
    let s := f.sublocales.trans k
    have test (u : X) : s (openSub u) = k (openSub (f u)) := by
      simp only [s, OrderIso.trans_apply, OrderIso.sublocales_open]
    refine ⟨f, restrict s, ?_, fun u => ?_⟩
    · unfold PreservesMass
      rw [extend_restrict]
      apply (randomValuation.outer_agree_iff random_fitted s random_fitted randomValuation).mpr
      intro u
      rw [test, ← price]
    rw [← extend_observed, extend_restrict, test]
    exact (reconstruction.apply_symm_apply _).trans
      ((h.presentation piece_lubs basis.principalIdeals).iso_open fy (f u))
  rintro ⟨f, e, _, eq⟩
  let g := f.symm.sublocales.trans ((extend e).trans reconstruction)
  have lab (v : Y) : g (openSub v) = t v := by
    obtain ⟨u, rfl⟩ := f.surjective v
    simp only [g, OrderIso.trans_apply, OrderIso.sublocales_open, OrderIso.symm_apply_apply,
      extend_observed, eq]
  rw [show t = g ∘ openSub from (funext lab).symm]
  exact (of_iso fy g).pieceTests

/-- Every family in the unrestricted orbit is also in the orbit under
symmetries fixing the price of *every* sublocale. -/
theorem same_families (e : Piece ≃o Piece) :
    ∃ d : Piece ≃o Piece, PreservesMass d ∧
      BoundedJoinIdeal.congr d '' Set.range observed =
        BoundedJoinIdeal.congr e '' Set.range observed := by
  let t := BoundedJoinIdeal.congr e ∘ observed
  have h : PieceTests t := by
    rw [show t = ((extend e).trans reconstruction) ∘ openSub from
      (funext (extend_observed e)).symm]
    exact (of_iso random_fitted _).pieceTests
  obtain ⟨f, d, price, eq⟩ := (classification random_basis random_clopen_cover t).mp h
  refine ⟨d, price, ?_⟩
  rw [← Set.range_comp, ← Set.range_comp,
    show BoundedJoinIdeal.congr d ∘ observed = t ∘ f from funext eq, f.surjective.range_comp]

end
end CantorSpace.NullPieces
