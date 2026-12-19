/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.Fubini
import LocaleLean.Integration.TonelliPoint
import LocaleLean.Integration.FirstHeads
import LocaleLean.Reals.Evaluation

/-! # A genuine ∞ minus ∞ section

Ben's first head on toss m triggers a payment of 2^m if Ada's first m
tosses are tails. The payment is positive for odd m and negative for even m.
At most one payment triggers. The integral of the magnitude is one, yet
fixing Ada at all tails makes both section integrals infinite.
-/

namespace CantorSpace.FirstHeadGame
open TopologicalSpace LocaleLean LocaleLean.Integration LowerFunction
open SigmaCompleteLattice SigmaValuation SigmaFrame SigmaFrame.Tensor
open scoped LocaleIntegral ENNReal
noncomputable section

abbrev Coins := Opens (ℕ → Bool)
local instance : DecidableEq Coins := Classical.typeDecidableEq _

/-- The index n counts Ben's tails before the first head. -/
def wait (n : ℕ) : Coins := (cylinder (Finset.range (n + 1)) (fun _ => false)).elt

def payment (n : ℕ) : 𝓛₊ (Coins ⊗σ Coins) :=
  step (2 ^ (n + 1)) (tmul (wait n) (firstHeads n).elt)

/-- Sum the payments for one parity of toss numbers. -/
def side (offset : ℕ) : 𝓛₊ (Coins ⊗σ Coins) :=
  supSeq fun N => ∑ k ∈ Finset.range N, payment (2 * k + offset)

theorem payment_integral (μ : SigmaValuation Coins) (n : ℕ) :
    (∫ₗ payment n ∂(μ ⊗ᵥ cantorValuation)) = μ (wait n) := by
  rw [payment, layerIntegral_step, prod_tmul, firstHeads_probability, Rat.cast_pow, Rat.cast_ofNat,
    ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat, mul_left_comm,
    ← mul_pow, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_pow, mul_one]

theorem side_integral (μ : SigmaValuation Coins) (i : ℕ) :
    (∫ₗ side i ∂(μ ⊗ᵥ cantorValuation)) = ∑' k : ℕ, μ (wait (2 * k + i)) := by
  rw [side, layerIntegral_supSeq_sum]
  exact tsum_congr fun k => payment_integral μ _

theorem side_mass (i : ℕ) :
    (∫ₗ side i ∂(cantorValuation ⊗ᵥ cantorValuation)) =
      cantorValuation (σSup fun k => (firstHeads (2 * k + i)).elt) := by
  rw [side_integral, cantorValuation.countably_additive
    (fun a b h => firstHeads_disjoint (by omega))]
  exact tsum_congr fun k => by rw [wait, cylinder_probability, Finset.card_range,
    firstHeads_probability]

theorem positive_mass :
    (∫ₗ side 0 ∂(cantorValuation ⊗ᵥ cantorValuation)) = ENNReal.ofReal (2 / 3) :=
  (side_mass 0).trans randomOddHeads_probability

theorem negative_mass :
    (∫ₗ side 1 ∂(cantorValuation ⊗ᵥ cantorValuation)) = ENNReal.ofReal (1 / 3) := by
  rw [side_mass]
  change cantorValuation evenHeads = _
  have h := randomValuation.map_sup_of_Disjoint randomOddHeads.isCompl'.disjoint
  rw [randomOddHeads.isCompl'.sup_eq_top, IsProbabilityValuation.measure_top,
    randomOddHeads_probability] at h
  change randomValuation randomOddHeads.compl = _
  apply (ENNReal.add_right_inj (ENNReal.ofReal_ne_top (r := 2 / 3))).mp
  rw [← h, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

def game : IntegrablePair (cantorValuation ⊗ᵥ cantorValuation) where
  pos := side 0
  neg := side 1
  pos_fin := by rw [positive_mass]; exact ENNReal.ofReal_ne_top
  neg_fin := by rw [negative_mass]; exact ENNReal.ofReal_ne_top

theorem signed_expectation :
    (SignedLayer.mk game).inner.integral = 1 / 3 ∧
      (SignedLayer.mk game).flip.inner.integral = 1 / 3 := by
  rw [← fubini, SignedLayer.integral_inner, SignedLayer.integral_mk]
  simp only [game, positive_mass, negative_mass,
    ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 2 / 3),
    ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 3)]
  norm_num

/-- Every actual pair of streams has finite payoff. Ben's stream can
activate at most one term in either series. -/
theorem finite_play (x y : ℕ → Bool) (i : ℕ) :
    (∫ₗ side i ∂(dirac (Reals.C.opensPoint x) ⊗ᵥ dirac (Reals.C.opensPoint y))) ≠ ⊤ := by
  let ρ := dirac (Reals.C.opensPoint x) ⊗ᵥ dirac (Reals.C.opensPoint y)
  have zero (n : ℕ) (h : y ∉ (firstHeads n).elt) : (∫ₗ payment n ∂ρ) = 0 := by
    have e : ¬ Reals.C.opensPoint y (firstHeads n).elt := h
    rw [payment, layerIntegral_step, prod_tmul, dirac_apply, dirac_apply, ite_eq_right e,
      mul_zero, mul_zero]
  rw [side, layerIntegral_supSeq_sum]
  by_cases h : ∃ k : ℕ, y ∈ (firstHeads (2 * k + i)).elt
  · obtain ⟨k, hk⟩ := h
    rw [tsum_eq_single k]
    · rw [payment, layerIntegral_step]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ρ.measure_ne_top _)
    · intro j hj
      apply zero
      intro e
      have bad : y ∈ (firstHeads (2 * k + i)).elt ⊓ (firstHeads (2 * j + i)).elt := ⟨hk, e⟩
      rw [(firstHeads_disjoint (by omega : 2 * k + i ≠ 2 * j + i)).eq_bot] at bad
      exact bad
  · have e (k : ℕ) := zero _ (not_exists.mp h k)
    change (∑' k : ℕ, ∫ₗ payment (2 * k + i) ∂ρ) ≠ ⊤
    simp_rw [e]
    simp

/-- Each side separately diverges on the all-tails section. -/
theorem exceptional_section (i : ℕ) :
    (∫ₗ innerIntegral cantorValuation (side i) ∂(dirac (Reals.C.opensPoint (fun _ => false)))) =
      ⊤ := by
  rw [layerIntegral_innerIntegral, side_integral]
  have h (n : ℕ) : Reals.C.opensPoint (fun _ => false) (wait n) := by
    change (fun _ => false) ∈ wait n
    simp [wait]
  simp only [dirac_apply, h, ite_true]
  rw [ENNReal.tsum_eq_iSup_nat]
  simp [ENNReal.iSup_natCast]


private theorem section_bound (i n : ℕ) (x : ℕ → Bool) (hx : x n = true) :
    (∫ₗ innerIntegral cantorValuation (side i) ∂(dirac (Reals.C.opensPoint x))) ≤ n := by
  rw [layerIntegral_innerIntegral, side_integral, tsum_eq_sum (s := Finset.range n)]
  · calc
      _ ≤ ∑ _k ∈ Finset.range n, (1 : ℝ≥0∞) := by
        apply Finset.sum_le_sum
        intro k _
        rw [dirac_apply]
        split <;> simp
      _ = _ := by simp
  · intro k hk
    have hn : n ≤ k := le_of_not_gt (by simpa using hk)
    have no : ¬ Reals.C.opensPoint x (wait (2 * k + i)) := by
      change x ∉ wait (2 * k + i)
      rw [wait, mem_cylinder]
      intro e
      exact (by decide : true ≠ false) (hx.symm.trans (e n (Finset.mem_range.mpr (by omega))))
    rw [dirac_apply, ite_eq_right no]

private theorem avoids_large (n : ℕ) :
    (firstHeads n).elt ⊓ (game.inner.pos + game.inner.neg).above (↑(n + n : ℕ)) = ⊥ := by
  apply bot_unique
  intro x hx
  have e := (mem_firstHeads.mp hx.1).1
  have h := (dirac_above_iff (Reals.C.opensPoint x) (game.inner.pos + game.inner.neg)
    (Nat.cast_nonneg (n + n))).mp hx.2
  rw [layerIntegral_add, Rat.cast_natCast, ENNReal.ofReal_natCast, Nat.cast_add] at h
  exact (not_lt_of_ge (add_le_add (section_bound 0 n x e) (section_bound 1 n x e))) h

private theorem random_firstHeads_cover :
    σSup (fun n => randomMap (firstHeads n).elt) = ⊤ := by
  rw [← randomMap.map_σSup (fun n => (firstHeads n).elt)]
  apply top_unique
  rw [← randomMap_openCompl (fun _ => false), ← parity_cover]
  apply randomMap.monotone
  exact sup_le (σSup_le _ _ fun k => le_σSup (fun n => (firstHeads n).elt) (2 * k))
    (σSup_le _ _ fun k => le_σSup (fun n => (firstHeads n).elt) (2 * k + 1))

/-- In this example the bounded regions even cover by opens on Ran.
The entire exceptional sublocale becomes empty. -/
theorem exceptional_removed :
    infiniteLocus ((game.inner.pos + game.inner.neg).pullback randomMap) = ⊥ := by
  let f := (game.inner.pos + game.inner.neg).pullback randomMap
  let Z := infiniteLocus f
  have hz (n : ℕ) : Z.rel (randomMap (firstHeads n).elt) ⊥ := by
    apply SigmaSublocale.iInf_le (fun i => SigmaSublocale.openSub (f.above i)) (n + n)
    change randomMap (firstHeads n).elt ⊓ randomMap ((game.inner.pos + game.inner.neg).above
      (↑(n + n : ℕ))) = ⊥ ⊓ _
    rw [← randomMap.map_inf, avoids_large, randomMap.map_bot, bot_inf_eq]
  have ht := Z.σSup_congr (f := fun n => randomMap (firstHeads n).elt) (g := fun _ => ⊥) hz
  rw [random_firstHeads_cover, σSup_const] at ht
  have he (a : RandomOpens) : Z.rel a ⊥ := by
    simpa only [inf_top_eq, inf_bot_eq] using Z.inf_congr (Z.refl a) ht
  apply bot_unique
  exact fun a b _ => Z.trans (he a) (Z.symm (he b))

end
end CantorSpace.FirstHeadGame
