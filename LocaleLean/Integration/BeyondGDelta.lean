/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/

import LocaleLean.Integration.DenseSurvivor
import LocaleLean.Integration.ExactException

/-! # A nonempty null sublocale containing no nonempty Gδ sublocale

On random fair-coin space even a countable conjunction of positive tests
cannot isolate any nonempty piece of the smallest dense sublocale.
Every integrable lower payoff infinite there is infinite elsewhere too.
-/

open scoped LocaleIntegral ENNReal
namespace CantorSpace.NullPieces
open LocaleLean.Integration SigmaCompleteLattice SigmaValuation SigmaSublocale
noncomputable section
local notation "X" => RandomOpens
local notation "D" => (densestSub : SigmaSublocale X)

private theorem has_open_piece {Y : SigmaSublocale X} (ne : Y ≠ ⊥) (sub : Y ≤ D) :
    ∃ W : Clopen X, W.elt ≠ ⊥ ∧ ∀ A ≤ W.elt, Y.rel ⊥ A → A = ⊥ := by
  classical
  obtain ⟨B, basis⟩ := prefix_basis
  let C (i : ℕ) := if Y.rel ⊥ (B i).elt then (B i).elt else ⊥
  let K := σSup C
  have kill : Y.rel ⊥ K := by
    rw [← σSup_const (⊥ : X)]
    apply Y.σSup_congr
    intro i
    unfold C
    split
    · assumption
    · exact Y.refl _
  have missed : ¬ IsDense (openSub K) := by
    intro dense
    have le := sub.trans (le_densestSub dense)
    have emp : openSub K ⊓ Y = ⊥ := by
      apply bot_unique
      intro U V _
      rw [openSub_inf_rel]
      have all (A : X) : Y.rel ⊥ (A ⊓ K) := by
        simpa only [inf_bot_eq] using Y.inf_congr (Y.refl A) kill
      exact Y.trans (Y.symm (all U)) (all V)
    exact ne ((inf_eq_right.mpr le).symm.trans emp)
  unfold IsDense at missed
  push Not at missed
  obtain ⟨U, e, hu⟩ := missed
  change ⊥ ⊓ K = U ⊓ K at e
  rw [bot_inf_eq] at e
  obtain ⟨i, hi, ni⟩ := basis U ⊥ (mt bot_unique hu)
  refine ⟨B i, mt Eq.le ni, fun A le r => ?_⟩
  by_contra ha
  obtain ⟨j, hj, nj⟩ := basis A ⊥ (mt bot_unique ha)
  have h : Y.rel ⊥ (B j).elt := by
    simpa only [inf_bot_eq, inf_eq_left.mpr hj] using Y.inf_congr (Y.refl (B j).elt) r
  have jK : (B j).elt ≤ K := le_trans (by unfold C; rw [ite_eq_left h]) (le_σSup C j)
  exact nj ((le_inf (hj.trans (le.trans hi)) jK).trans e.ge)

/-- No nonempty part of the smallest dense sublocale is a countable
intersection of opens of the ambient random locale. -/
theorem no_gdelta_inside {Y : SigmaSublocale X} (sub : Y ≤ D) (g : Y.IsGDelta) :
    Y = ⊥ := by
  by_contra ne
  obtain ⟨W, nw, dense⟩ := has_open_piece ne sub
  obtain ⟨U, eq⟩ := g
  let E (k : ℕ) := U k ⊔ W.compl
  have d (k) : IsDense (openSub (E k)) := by
    intro A a
    change ⊥ ⊓ (U k ⊔ W.compl) = A ⊓ (U k ⊔ W.compl) at a
    rw [bot_inf_eq, inf_sup_left] at a
    have ub : A ⊓ U k = ⊥ := bot_unique (le_sup_left.trans a.ge)
    have wc : A ⊓ W.compl = ⊥ := bot_unique (le_sup_right.trans a.ge)
    apply dense _ (W.isCompl'.le_left_iff.mpr (disjoint_iff.mpr wc))
    apply eq.le.trans (SigmaSublocale.iInf_le _ k)
    change ⊥ ⊓ U k = A ⊓ U k
    rw [bot_inf_eq, ub]
  have pos : randomValuation W.elt ≠ 0 := fun e =>
    nw (randomValuation_faithful _ _ bot_le (randomValuation.map_bot.trans e.symm)).symm
  obtain ⟨V, small, dv, keep⟩ := dense_survivor E d
    (ENNReal.toReal_pos pos (randomValuation.measure_ne_top _))
  have le : openSub W.elt ⊓ part (closedSub V) ≤ Y := by
    rw [eq]
    apply SigmaSublocale.le_iInf
    intro n
    apply le_trans (inf_le_inf_left _ (keep n))
    unfold E
    rw [← openSub_inf, openSub_le_openSub_iff, inf_sup_left,
      W.isCompl'.inf_eq_bot, sup_bot_eq]
    exact inf_le_right
  have null : openSub W.elt ⊓ part (closedSub V) = ⊥ := by
    apply bot_unique
    exact (le_inf (le.trans (sub.trans (le_densestSub dv)))
      (inf_le_right.trans (part_le _))).trans (openSub_inf_closedSub_eq_bot V).le
  have a : (openSub W.elt ⊓ part (closedSub V)).rel ⊥ ⊤ := by rw [null]; trivial
  rw [openSub_inf_rel, bot_inf_eq, top_inf_eq, part_rel_bot] at a
  change ⊥ ⊔ V = W.elt ⊔ V at a
  rw [bot_sup_eq] at a
  exact small.not_ge (ENNReal.toReal_mono (randomValuation.measure_ne_top _)
    (randomValuation.mono (sup_eq_right.mp a.symm)))

theorem densest_null : randomValuation.outerSub D = 0 :=
  le_zero_iff.mp ((randomValuation.outerSub_mono (le_densestSub
    (show IsDense (part ⊤) from fun A h => ((part_rel_bot ⊤ A).mp h).symm))).trans
      (part_null ⊤).le)

theorem densest_nonempty : D ≠ ⊥ := by
  intro e
  have d : IsDense D := densestSub_isDense
  rw [e] at d
  exact top_ne_bot (d ⊤ trivial)

theorem densest_not_gdelta : ¬ (D).IsGDelta :=
  fun g => densest_nonempty (no_gdelta_inside le_rfl g)

/-- Every nonempty sublocale inside D is contained strictly in the
infinite locus of some finite-cost game, and equality is impossible. -/
theorem strict_infinite {Y : SigmaSublocale X} (sub : Y ≤ D) (ne : Y ≠ ⊥) :
    (∃ f : 𝓛₊ X, (∫ₗ f ∂randomValuation) ≠ ⊤ ∧ Y < infiniteLocus f) ∧
    ∀ f : 𝓛₊ X, infiniteLocus f ≠ Y := by
  have no (f : 𝓛₊ X) (e : infiniteLocus f = Y) : False :=
    ne (no_gdelta_inside sub ⟨fun n => f.above n, e.symm⟩)
  obtain ⟨f, fin, cover⟩ := (Conditioning.null_iff_infinite randomValuation).mp
    (le_zero_iff.mp ((randomValuation.outerSub_mono sub).trans densest_null.le))
  exact ⟨⟨f, fin, lt_of_le_of_ne cover (Ne.symm (no f))⟩, no⟩

end
end CantorSpace.NullPieces
