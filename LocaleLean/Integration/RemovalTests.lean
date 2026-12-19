/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/

import LocaleLean.Integration.BeyondGDelta
import LocaleLean.Integration.ExactRemoval

/-! # A countable list of observation changes cannot distinguish all null parts

For a nonempty part of the smallest dense sublocale, every countable
list of changes gives identical empty-inverse-image answers for a
strictly larger null region. The larger one is itself exactly removable.
Thus no fixed countable list gives all the information contained in the
collection of individual prices.
-/

open scoped LocaleIntegral
namespace CantorSpace.NullPieces
open LocaleLean.Integration Conditioning SigmaSublocale NoAlarm
noncomputable section
local notation "X" => RandomOpens
local notation "D" => (densestSub : SigmaSublocale X)
variable {T : ℕ → Type*} [∀ i, SigmaFrame (T i)] (b : ∀ i, X →σ T i)

/-- No hypotheses on the new reports or their laws are required. -/
theorem same_removals {Z : SigmaSublocale X} (le : Z ≤ D) (ne : Z ≠ ⊥) :
    ∃ G, Z < G ∧ G.IsGDelta ∧ randomValuation.outerSub G = 0 ∧
      ∀ i, pullback (b i) Z = ⊥ ↔ pullback (b i) G = ⊥ := by
  have pick (i : ℕ) :
      ∃ G, IsGDelta G ∧ Z ≤ G ∧ (pullback (b i) Z = ⊥ → pullback (b i) G = ⊥) := by
    by_cases h : pullback (b i) Z = ⊥
    · obtain ⟨G, g, h₁, h₂⟩ := removed_gdelta random_fitted _ h
      exact ⟨G, g, h₁, fun _ => h₂⟩
    have t : IsGDelta (⊤ : SigmaSublocale X) :=
      ⟨fun _ => ⊤, top_unique (SigmaSublocale.le_iInf _ _ fun _ =>
        by rw [openSub_top]) |>.symm⟩
    exact ⟨⊤, t, le_top, fun e => (h e).elim⟩
  choose H good sub imp using pick
  obtain ⟨f, cost, cov⟩ := (null_iff_infinite randomValuation).mp densest_null
  let F : ℕ → SigmaSublocale X := fun
    | 0 => infiniteLocus f
    | n+1 => H n
  let G := SigmaSublocale.iInf F
  have inside : Z ≤ G := by
    apply SigmaSublocale.le_iInf
    rintro (_ | n)
    · exact le.trans cov
    · exact sub n
  have g : G.IsGDelta := by
    apply IsGDelta.iInf
    rintro (_ | n)
    · exact ⟨fun k => f.above k, rfl⟩
    · exact good n
  have strict : ¬ G ≤ D :=
    fun a => ne (bot_unique (inside.trans (no_gdelta_inside a g).le))
  refine ⟨G, lt_of_le_of_ne inside (fun e => strict (e.ge.trans le)), g, ?_, fun i => ⟨?_, ?_⟩⟩
  · exact le_zero_iff.mp ((randomValuation.outerSub_mono (SigmaSublocale.iInf_le F 0)).trans
      (outerSub_infiniteLocus randomValuation cost).le)
  · exact fun e => bot_unique ((pullback_mono _ (SigmaSublocale.iInf_le F (i+1))).trans
      (imp i e).le)
  · exact fun e => bot_unique ((pullback_mono _ inside).trans e.le)

/-- Simultaneous indistinguishability and a tailored separating price. -/
theorem countable_misses :
    ∃ G, D < G ∧ randomValuation.outerSub G = 0 ∧
      (∀ i, pullback (b i) D = ⊥ ↔ pullback (b i) G = ⊥) ∧
      ∃ (f : 𝓛₊ X) (hf : f ≤ 1),
        let p := base random_fitted (boundedPrice randomValuation f hf)
        pullback p D = ⊥ ∧ pullback p G ≠ ⊥ := by
  obtain ⟨G, lt, _, null, same⟩ := same_removals b le_rfl densest_nonempty
  refine ⟨G, lt, null, same, ?_⟩
  have h := mt (le_null_iff_removal randomValuation random_fitted randomValuation_faithful
    densest_null G).mpr lt.not_ge
  push Not at h
  obtain ⟨f, hf, a, d⟩ := h
  exact ⟨f, hf, a, d⟩

/-- Every observer in the list that removes D also removes one common,
nonempty null part disjoint from D. -/
theorem disjoint_companion :
    ∃ N, N ≠ ⊥ ∧ N ⊓ D = ⊥ ∧ randomValuation.outerSub N = 0 ∧
      ∀ i, pullback (b i) D = ⊥ → pullback (b i) N = ⊥ := by
  obtain ⟨G, lt, _, null, same⟩ := same_removals b le_rfl densest_nonempty
  have bad := lt.not_ge
  rw [isFitted_le_iff random_fitted] at bad
  push Not at bad
  obtain ⟨U, du, gu⟩ := bad
  let N := G ⊓ closedSub U
  have ne : N ≠ ⊥ := fun e =>
    gu ((openSub_isCompl_closedSub U).le_left_iff.mpr (disjoint_iff.mpr e))
  refine ⟨N, ne, ?_, le_zero_iff.mp ((randomValuation.outerSub_mono inf_le_left).trans null.le),
    fun i h => bot_unique ((pullback_mono _ inf_le_left).trans ((same i).mp h).le)⟩
  rw [inf_comm]
  exact bot_unique ((inf_le_inf du inf_le_right).trans (openSub_inf_closedSub_eq_bot U).le)

end
end CantorSpace.NullPieces
