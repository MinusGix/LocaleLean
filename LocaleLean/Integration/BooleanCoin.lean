/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.NullAtoms
import LocaleLean.Integration.NullBoolean
import LocaleLean.Integration.BooleanPresentation
import LocaleLean.Integration.RandomCantorPoint
import LocaleLean.SigmaSublocale.PointAtoms
import LocaleLean.SigmaSublocale.Observable

/-! # The Boolean fair-coin space

This atomless, fitted, faithfully measured example satisfies the exact
selection hypothesis, but its only null sublocale is bottom.
-/

namespace CantorSpace
open SigmaSublocale SigmaValuation NoAlarm LocaleLean.Integration.Conditioning

/-- Every σ-locale mapping to random coins is pointless and has no atoms. -/
theorem no_atom_of_coin_map {X : Type*} [SigmaFrame X] (p : RandomOpens →σ X)
    (Y : SigmaSublocale X) : ¬ IsAtom Y :=
  fun h => randomOpens_no_points.false ((Point.ofAtom h).comp p)

namespace BooleanCoin
noncomputable section

abbrev Events := Hull randomValuation random_fitted
abbrev law : SigmaValuation Events := mass randomValuation random_fitted
abbrev tests : RandomOpens →σ Events := embed randomValuation random_fitted

theorem boolean : ComplementedLattice Events := hull_boolean random_fitted
theorem fit : IsFitted Events := fitted_boolean boolean
theorem strict : Random.IsFaithful law := faithful _ _
theorem total : law ⊤ = 1 := by
  rw [← tests.map_top]
  exact (mass_embed _ _ ⊤).trans IsProbabilityValuation.measure_top

theorem no_atoms (Y : SigmaSublocale Events) : ¬ IsAtom Y := no_atom_of_coin_map tests Y

theorem null_iff (Y : SigmaSublocale Events) : law.outerSub Y = 0 ↔ Y = ⊥ :=
  Random.boolean_null_iff law fit strict boolean Y

theorem null_order_trivial : Subsingleton ↥law.nullPieces :=
  ⟨fun a b => Subtype.ext (((null_iff _).mp a.property).trans ((null_iff _).mp b.property).symm)⟩

theorem no_cover : SupSet.sSup law.nullPieces ≠ ⊤ := by
  intro h
  have le : SupSet.sSup law.nullPieces ≤ ⊥ :=
    SigmaSublocale.sSup_le fun _ hx => ((null_iff _).mp hx).le
  have eq := law.outerSub_mono le
  rw [h, law.outerSub_top, total, law.outerSub_bot] at eq
  exact one_ne_zero (le_zero_iff.mp eq)

theorem no_countable_basis : ¬ SigmaFrame.HasCountableBasis Events :=
  fun b => no_cover ((law.null_cover_iff_atoms b fit).mpr
    fun Y h => (no_atoms Y h).elim)

/-- The failure concerns generation by nulls. The uniform representation
theorem for intervals does apply here. -/
theorem selection : Order.GeneratedByCountableSubcovers (SigmaSublocale Events) :=
  strict.generated

/-- Test the original observable logic in the larger Boolean space. -/
def candidate : RandomOpens → SigmaSublocale Events := openSub ∘ tests

theorem local_laws : Observable.LocalLaws candidate := Observable.open_laws.comp tests

theorem candidate_injective : Function.Injective candidate := by
  intro x y eq
  apply injective_of_faithful _ random_fitted randomValuation_faithful
  exact le_antisymm (openSub_le_openSub_iff.mp eq.le) (openSub_le_openSub_iff.mp eq.ge)

theorem candidate_mass (u : RandomOpens) : law.outerSub (candidate u) = randomValuation u :=
  (law.outerSub_openSub _).trans (mass_embed _ _ u)

/-- The image of the old tests is meet-dense, even in this example. -/
theorem meet_dense : Observable.MeetDense candidate := by
  intro Y Z h
  obtain ⟨a, rfl⟩ := closed_of_boolean_base strict.principalIdeals boolean Y
  obtain ⟨U, V, c, rfl⟩ := (hull_covers random_fitted).normal_form strict
    (complemented _ _) a
  apply le_closedSub_σSup
  intro n
  have comp : IsCompl (candidate (U n)) (openSub (V n)) := by
    apply IsCompl.of_eq
    · change openSub (tests _) ⊓ _ = _
      rw [← openSub_inf, (c n).inf_eq_bot, openSub_bot]
    change openSub (tests _) ⊔ _ = _
    rw [← openSub_sup, (c n).sup_eq_top, openSub_top]
  have eq := comp.left_unique (closedSub_isCompl_openSub _)
  exact (h _ ((closedSub_σSup_le V n).trans eq.ge)).trans eq.le

/-- The simultaneous witness already fails for the whole space.
Every nonempty Boolean piece has positive mass. Dense opens can be
arbitrarily cheap, and their images keep those prices. -/
theorem misses_dense_witness (Z : SigmaSublocale Events) (ne : Z ≠ ⊥) :
    ∃ v : RandomOpens, (∀ a, a ⊓ v ≤ ⊥ → a ≤ ⊥) ∧ ¬ Z ≤ candidate v := by
  have pos := mt (null_iff Z).mp ne
  have fin := ne_top_of_le_ne_top (law.measure_ne_top _) (law.outerSub_le_top Z)
  obtain ⟨b, basis⟩ := NullPieces.random_basis
  have hit (a : RandomOpens) (ha : a ≠ ⊥) : ∃ i, b i ≤ a ∧ b i ≠ ⊥ := by
    by_contra! fail
    exact ha (bot_unique (basis a _ fun i hi => (fail i hi).le))
  obtain ⟨v, small, dense⟩ := CountablePrices.small_alarm_of_basis
    (SigmaFrameHom.id : RandomOpens →σ RandomOpens) b hit (ENNReal.toReal_pos pos fin)
  refine ⟨v, fun a le => ?_, fun sub => small.not_ge (ENNReal.toReal_mono
    (randomValuation.measure_ne_top _) ((law.outerSub_mono sub).trans (candidate_mass v).le))⟩
  by_contra miss
  exact dense a (fun e => miss e.le) (bot_unique le)

theorem no_witnesses : ¬ Observable.Witnesses candidate := by
  intro h
  have nz : (⊥ : RandomOpens) ≠ ⊤ := by
    intro e
    have t := congrArg randomValuation e
    rw [randomValuation.map_bot, IsProbabilityValuation.measure_top] at t
    exact zero_ne_one t
  obtain ⟨Z, ne, hz⟩ := (Observable.witnesses_iff NullPieces.random_basis.principalIdeals).mp h ⊥ nz
  obtain ⟨v, d, miss⟩ := misses_dense_witness Z ne
  exact miss (hz v d)

end
end BooleanCoin
end CantorSpace
