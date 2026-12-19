/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/

import LocaleLean.Integration.NestedDecisions
import LocaleLean.Integration.DeadlineIndex

/-! # Null regions that one bounded price can remove exactly

On a faithful finite fitted base, a sublocale is the largest sublocale
with empty inverse image under some price observation iff it is null
and a countable intersection of opens. Even for more complicated null
regions, comparison against all such observations recovers inclusion.
-/

open scoped LocaleIntegral
namespace SigmaSublocale
variable {X Y T : Type*} [SigmaFrame X] [SigmaFrame Y] [SigmaFrame T]

/-- Removal passes to further refinements. -/
theorem removed_of_factor {b : X →σ Y} {c : X →σ T} (k : Y →σ T)
    (eq : ∀ U, k (b U) = c U) {Z : SigmaSublocale X} (h : pullback b Z = ⊥) :
    pullback c Z = ⊥ := by
  have a : pullback c Z ≤ pullback k (pullback b Z) := by
    apply le_pullback_of_forall
    intro A B e
    induction e with
    | base q => rw [eq, eq]; exact pullback_of_rel _ q
    | refl => exact (pullback _ _).refl _
    | symm _ ih => exact (pullback _ _).symm ih
    | trans _ _ i j => exact (pullback _ _).trans i j
    | inf_congr _ _ i j => rw [k.map_inf, k.map_inf]; exact (pullback _ _).inf_congr i j
    | σSup_congr _ ih => rw [k.map_σSup, k.map_σSup]; exact (pullback _ _).σSup_congr ih
  rw [h, pullback_bot] at a
  exact bot_unique a

end SigmaSublocale

namespace LocaleLean.Integration.Conditioning
open SigmaValuation SigmaCompleteLattice LowerFunction
open SigmaSublocale (IsFitted openSub pullback RemovesExactly)
noncomputable section
variable {X : Type*} [SigmaFrame X] (μ : SigmaValuation X) [IsFiniteValuation μ]
  (fit : IsFitted X) {E : ℕ → X}

/-- The staircase has a continuous version on the space deciding its
alarms, so it cannot remove any additional part. -/
theorem staircase_factors (anti : Antitone E) :
    let s := boundedPrice μ _ (staircase_le_one E)
    let t := requests μ E Set.univ
    ∃ k : Space fit s →σ Space fit t, ∀ U, k (base fit s U) = base fit t U := by
  intro s t
  let p : IntegrablePair μ := ⟨staircase E, 0, ne_top_of_le_ne_top
    (by rw [layerIntegral_one]; exact μ.measure_ne_top _)
    (layerIntegral_mono μ (staircase_le_one E)), by simp⟩
  let q := p.pullback _ (law_base fit t)
  have hp : q.pos.SeparatedCuts := by
    intro a b h
    obtain ⟨V, c⟩ := staircase_cuts anti (base fit t)
      (fun i => request_decided μ fit (E := E) (Set.mem_univ i)) a
    exact ⟨V, bot_unique ((inf_le_inf_right _ (q.pos.antitone h.le)).trans c.inf_eq_bot.le),
      c.sup_eq_top⟩
  have hn : q.neg.SeparatedCuts := by
    have e : q.neg = (0 : NonnegFunction (Space fit t)).toLower := by
      simp [q, IntegrablePair.pullback, p]
    rw [e]
    exact separatedCuts_toLower _
  obtain ⟨F, rep⟩ := q.exists_rep_of_separated (law_faithful fit t) hp hn
  obtain ⟨k, h, _⟩ := factors fit s (fitted fit t) (law_faithful fit t) _ (law_base fit t)
    (fun _ => F) (fun _ => ⟨p, rfl, rep⟩)
  exact ⟨k, h.1⟩

/-- Both forms of observation remove exactly the same regions. -/
theorem staircase_exact (faith : Random.IsFaithful μ) (anti : Antitone E)
    (small : ∀ n, (μ (E n)).toReal < 1 / (n + 1 : ℝ)) :
    RemovesExactly (base fit (boundedPrice μ _ (staircase_le_one E)))
      (SigmaSublocale.iInf fun i => openSub (E i)) := by
  intro Z
  constructor
  · intro h
    obtain ⟨k, eq⟩ := staircase_factors μ fit anti
    exact (decisions_exact μ fit faith anti small Z).mp
      (SigmaSublocale.removed_of_factor k eq h)
  intro le
  let s := boundedPrice μ _ (staircase_le_one E)
  obtain ⟨W, cov, c⟩ := cover_complements (law_faithful fit s) _ (law_base fit s) small
    (staircase_decides μ fit anti)
  exact pullback_eq_bot_of_cover _ (U := E) cov
    (fun i => le.trans (SigmaSublocale.iInf_le _ i)) (fun i => (c i).inf_eq_bot)

/-- Shrink a sequence of cheap covers to impose each of a prescribed
countable family of additional tests. -/
theorem nested_cover {Z : SigmaSublocale X} (hz : μ.outerSub Z = 0)
    {ε : ℝ} (he : 0 < ε)
    (U : ℕ → X) (h : ∀ i, Z ≤ openSub (U i)) :
    ∃ E : ℕ → X, Antitone E ∧ (∑' n, μ (E n)) < ENNReal.ofReal ε ∧
      (∀ n, (μ (E n)).toReal < 1 / (n + 1 : ℝ)) ∧
      Z ≤ (SigmaSublocale.iInf fun n => openSub (E n)) ∧ ∀ n, E n ≤ U n := by
  have meet (A B) (a : Z ≤ openSub A) (b : Z ≤ openSub B) : Z ≤ openSub (A ⊓ B) := by
    rw [SigmaSublocale.openSub_inf]
    exact le_inf a b
  obtain ⟨V, anti, total, cheap⟩ := summable_exceptions meet (null_neighborhood hz) he
  let E (n : ℕ) := V n ⊓ (Finset.range (n+1)).inf U
  refine ⟨E, fun i j le => inf_le_inf (anti le)
    (Finset.inf_mono (Finset.range_mono (Nat.succ_le_succ le))),
    (tsum_le_tsum (fun n => μ.mono (show E n ≤ V n from inf_le_left))).trans_lt total,
    fun n => (ENNReal.toReal_mono (μ.measure_ne_top _) (μ.mono inf_le_left)).trans_lt
      (cheap n).1, ?_, fun n => inf_le_right.trans
        (Finset.inf_le (Finset.mem_range.mpr (Nat.lt_succ_self n)))⟩
  apply SigmaSublocale.le_iInf
  intro n
  refine meet _ _ (cheap n).2 ?_
  suffices a : ∀ t : Finset ℕ, Z ≤ openSub (t.inf U) from a _
  intro t
  induction t using Finset.induction_on with
  | empty => simp [SigmaSublocale.openSub_top]
  | insert j t hj ih => rw [Finset.inf_insert]; exact meet _ _ (h j) ih

/-- Exact removal by a single bounded observation has a sharp
presentation requirement in addition to the numerical condition. -/
theorem exact_removal_iff (faith : Random.IsFaithful μ) (Z : SigmaSublocale X) :
    (∃ (f : 𝓛₊ X) (hf : f ≤ 1), RemovesExactly (base fit (boundedPrice μ f hf)) Z) ↔
      μ.outerSub Z = 0 ∧ Z.IsGDelta := by
  constructor
  · rintro ⟨f, hf, h⟩
    exact ⟨(null_iff_bounded_price fit _).mpr ⟨f, hf, (h Z).mpr le_rfl⟩, h.isGDelta fit⟩
  rintro ⟨hz, U, eq⟩
  obtain ⟨E, a, _, c, le, sub⟩ := nested_cover μ hz zero_lt_one U fun i =>
    eq.le.trans (SigmaSublocale.iInf_le _ i)
  have e : Z = SigmaSublocale.iInf fun i => openSub (E i) :=
    le_antisymm le (le_trans (SigmaSublocale.le_iInf _ _ fun i =>
      (SigmaSublocale.iInf_le _ i).trans (SigmaSublocale.openSub_mono (sub i))) eq.ge)
  rw [e]
  exact ⟨_, staircase_le_one E, staircase_exact μ fit faith a c⟩

/-- Observations collectively distinguish all null sublocales, including
those that no observation removes exactly on its own. -/
theorem le_null_iff_removal (faith : Random.IsFaithful μ) {Z : SigmaSublocale X}
    (hz : μ.outerSub Z = 0) (A : SigmaSublocale X) :
    A ≤ Z ↔ ∀ (f : 𝓛₊ X) (hf : f ≤ 1),
      pullback (base fit (boundedPrice μ f hf)) Z = ⊥ →
      pullback (base fit (boundedPrice μ f hf)) A = ⊥ := by
  constructor
  · exact fun le _ _ h => bot_unique ((SigmaSublocale.pullback_mono _ le).trans h.le)
  intro h
  rw [SigmaSublocale.isFitted_le_iff fit]
  intro U hu
  obtain ⟨E, a, _, c, le, sub⟩ := nested_cover μ hz zero_lt_one (fun _ => U) (fun _ => hu)
  have r := staircase_exact μ fit faith a c
  exact ((r A).mp (h _ (staircase_le_one E) ((r Z).mpr le))).trans
    ((SigmaSublocale.iInf_le _ 0).trans (SigmaSublocale.openSub_mono (sub 0)))

end
end LocaleLean.Integration.Conditioning
