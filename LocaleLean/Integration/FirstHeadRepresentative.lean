/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.Representative
import LocaleLean.Integration.FubiniCantor

/-! # The signed section of the first-head game is an even-toss indicator

If Ada starts with n tails, the positive and negative section integrals
count the odd and even indices from 1 through n. Their difference is one
exactly when her first head lands on an even toss.
-/

namespace CantorSpace.FirstHeadGame
open Reals LocaleLean LocaleLean.Integration LowerFunction
open SigmaCompleteLattice SigmaValuation
open scoped LocaleIntegral ENNReal
noncomputable section
local instance : DecidableEq Coins := Classical.typeDecidableEq _

private theorem side_count {x : ℕ → Bool} {n : ℕ} (hx : x ∈ (firstHeads n).elt) (i : ℕ) :
    (∫ₗ innerIntegral cantorValuation (side i) ∂(dirac (C.opensPoint x))) =
      ↑((n + 1 - i) / 2 : ℕ) := by
  rw [layerIntegral_innerIntegral, side_integral]
  obtain ⟨hh, ht⟩ := mem_firstHeads.mp hx
  have hit (k : ℕ) : C.opensPoint x (wait k) ↔ k < n := by
    change x ∈ wait k ↔ _
    rw [wait, mem_cylinder]
    constructor
    · intro e
      by_contra! h
      exact (by decide : true ≠ false) (hh.symm.trans (e n (Finset.mem_range.mpr (by omega))))
    · intro h j hj
      exact ht _ (by rw [Finset.mem_range] at hj; omega)
  rw [tsum_eq_sum (s := Finset.range ((n + 1 - i) / 2))]
  · calc
      _ = ∑ _k ∈ Finset.range ((n + 1 - i) / 2), (1 : ℝ≥0∞) := by
        apply Finset.sum_congr rfl
        intro k hk
        rw [Finset.mem_range] at hk
        rw [dirac_apply, ite_eq_left ((hit _).mpr (by omega))]
      _ = _ := by simp
  · intro k hk
    rw [Finset.mem_range] at hk
    rw [dirac_apply, ite_eq_right (mt (hit _).mp (by omega))]

private theorem balance (x : ℕ → Bool) :
    (∫ₗ game.inner.pos ∂(dirac (C.opensPoint x))) =
      ∫ₗ 𝟙ₒ evenHeads + game.inner.neg ∂(dirac (C.opensPoint x)) := by
  classical
  rw [layerIntegral_add, layerIntegral_indicator, dirac_apply]
  change (∫ₗ innerIntegral cantorValuation (side 0) ∂(dirac (C.opensPoint x))) =
    (if C.opensPoint x evenHeads then 1 else 0) +
      (∫ₗ innerIntegral cantorValuation (side 1) ∂(dirac (C.opensPoint x)))
  by_cases h : x = fun _ => false
  · subst x
    rw [exceptional_section, exceptional_section, _root_.add_top]
  have hm : x ∈ oddHeads ⊔ evenHeads := by rw [parity_cover]; exact h
  change x ∈ oddHeads ∨ x ∈ evenHeads at hm
  rcases hm with ho | he
  · have hn : ¬ C.opensPoint x evenHeads := fun e =>
      (show x ∈ (⊥ : Coins) from parity_disjoint.eq_bot ▸
        (show x ∈ oddHeads ⊓ evenHeads from ⟨ho, e⟩))
    rw [ite_eq_right hn, zero_add]
    change x ∈ (⨆ k, (firstHeads (2 * k)).elt) at ho
    obtain ⟨k, hk⟩ := TopologicalSpace.Opens.mem_iSup.mp ho
    rw [side_count hk, side_count hk, show (2*k + 1 - 0) / 2 = (2*k + 1 - 1) / 2 by omega]
  · rw [ite_eq_left (show C.opensPoint x evenHeads from he)]
    change x ∈ (⨆ k, (firstHeads (2 * k + 1)).elt) at he
    obtain ⟨k, hk⟩ := TopologicalSpace.Opens.mem_iSup.mp he
    rw [side_count hk, side_count hk, show (2*k + 1 + 1 - 0) / 2 =
      1 + (2*k + 1 + 1 - 1) / 2 by omega, Nat.cast_add, Nat.cast_one]

/-- Cross-addition remains meaningful even on the exceptional stream. -/
theorem game_balance : game.inner.pos = 𝟙ₒ evenHeads + game.inner.neg := by
  ext q
  by_cases h : q < 0
  · rw [negative _ _ h, negative _ _ h]
  rename_i x
  change C.opensPoint x (game.inner.pos.above q) ↔
    C.opensPoint x ((𝟙ₒ evenHeads + game.inner.neg).above q)
  rw [dirac_above_iff _ _ (le_of_not_gt h), dirac_above_iff _ _ (le_of_not_gt h), balance]

/-- A concrete continuous representative on the random quotient. -/
theorem game_representative :
    ((SignedLayer.mk game).inner.toRandom opens_isFitted).Represents (randomOddHeadsᶜ).χ := by
  let P : IntegrablePair randomValuation :=
    ⟨𝟙ₒ (randomOddHeadsᶜ).elt, 0,
      by rw [layerIntegral_indicator]; exact randomValuation.measure_ne_top _, by simp⟩
  let Q := game.inner.pullback randomMap randomValuation_map
  have he : SignedLayer.mk Q = SignedLayer.mk P := by
    rw [SignedLayer.mk_eq_iff,
      IntegrablePair.integralOn_eq_iff_faithful _ _ randomValuation_faithful]
    change game.inner.pos.pullback randomMap + 0 =
      𝟙ₒ (randomMap evenHeads) + game.inner.neg.pullback randomMap
    rw [add_zero, game_balance, pullback_add, pullback_indicator]
  change (SignedLayer.mk Q).Represents _
  rw [he]
  have h := P.represents_sub (NonnegFunction.char (randomOddHeadsᶜ)) 0
    (NonnegFunction.toLower_char _) NonnegFunction.toLower_zero
  rwa [NonnegFunction.toC_char, NonnegFunction.toC_zero, sub_zero] at h

end
end CantorSpace.FirstHeadGame
