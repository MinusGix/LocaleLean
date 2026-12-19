/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.PartitionSteps
import LocaleLean.Integration.FubiniCantor

/-! # A continuous integrable payoff with nowhere locally bounded average

Ben's first head on toss m selects a block of 2m flips starting at Ada's
toss m. Pay 4^m if that whole block is tails. Ben lives on the random
quotient, so the first-head cells cover. The payment is locally constant.
Its expectation is one. Yet any finite observation of Ada leaves room for
an arbitrarily late all-tails block, of conditional value at least 2^m.
-/

namespace CantorSpace.RareBlocks
open TopologicalSpace LocaleLean LocaleLean.Integration LowerFunction
open SigmaCompleteLattice SigmaValuation SigmaFrame SigmaFrame.Tensor
open scoped LocaleIntegral ENNReal
noncomputable section

abbrev Coins := Opens (ℕ → Bool)
local instance : DecidableEq Coins := Classical.typeDecidableEq _
local instance : DecidableEq RandomOpens := Classical.typeDecidableEq _

def block (n : ℕ) : Clopen Coins :=
  cylinder (Finset.Ico n (n + (n + 1 + (n + 1)))) (fun _ => false)

def cell (n : ℕ) : RandomOpens := randomMap (firstHeads n).elt

theorem cells_cover : σSup cell = ⊤ := by
  apply top_unique
  rw [← randomMap_openCompl (fun _ => false), ← parity_cover, randomMap.map_sup]
  unfold oddHeads evenHeads
  rw [randomMap.map_σSup, randomMap.map_σSup]
  exact sup_le (σSup_le _ _ fun k => le_σSup cell (2 * k))
    (σSup_le _ _ fun k => le_σSup cell (2 * k + 1))

def table : PartitionSteps (Coins ⊗σ RandomOpens) where
  V n := tmul ⊤ (cell n)
  U n := tmul (block n).elt (cell n)
  W n := tmul (block n).compl (cell n)
  c n := 2 ^ (n + 1 + (n + 1))
  cover := by rw [← tmul_σSup_right, cells_cover, tmul_top]
  disj := by
    intro i j h
    apply disjoint_iff.mpr
    rw [tmul_inf_tmul, cell, cell, ← randomMap.map_inf, (firstHeads_disjoint h).eq_bot,
      randomMap.map_bot, tmul_bot_right]
  split_cell n := by rw [← tmul_sup_left, (block n).isCompl'.sup_eq_top]
  separate n := by rw [tmul_inf_tmul, (block n).isCompl'.inf_eq_bot, tmul_bot_left]

def payout : NonnegFunction (Coins ⊗σ RandomOpens) := table.continuous.choose

theorem payout_lower : payout.toLower = table.lower := table.continuous.choose_spec

theorem payout_integral (μ : SigmaValuation Coins) :
    (∫ₗ payout.toLower ∂(μ ⊗ᵥ randomValuation)) =
      ∑' n : ℕ, (2 : ℝ≥0∞) ^ (n + 1) * μ (block n).elt := by
  rw [payout_lower, table.integral]
  apply tsum_congr
  intro n
  simp only [table, cell, prod_tmul, randomValuation_map, firstHeads_probability,
    Rat.cast_pow, Rat.cast_ofNat, ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2),
    ENNReal.ofReal_ofNat]
  rw [pow_add, mul_assoc, mul_left_comm (2 ^ (n + 1) : ℝ≥0∞) (μ _),
    ← mul_pow, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_pow, mul_one]

theorem expectation : (∫ₗ payout.toLower ∂(cantorValuation ⊗ᵥ randomValuation)) = 1 := by
  rw [payout_integral]
  have e (n : ℕ) : (2 : ℝ≥0∞) ^ (n + 1) * cantorValuation (block n).elt =
      (2⁻¹ : ℝ≥0∞) ^ (n + 1) := by
    rw [block, cylinder_probability, Nat.card_Ico, Nat.add_sub_cancel_left,
      pow_add (2⁻¹ : ℝ≥0∞) (n + 1) (n + 1),
      ← mul_assoc, ← mul_pow, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_pow, one_mul]
  simp_rw [e, pow_succ]
  rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric]
  have h : (2⁻¹ : ℝ≥0∞) < 1 := ENNReal.inv_lt_one.mpr (by norm_num)
  apply (ENNReal.toReal_eq_toReal_iff' (ENNReal.mul_ne_top
    (ENNReal.inv_ne_top.mpr (tsub_pos_of_lt h).ne') h.ne_top) ENNReal.one_ne_top).mp
  rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_sub_of_le h.le ENNReal.one_ne_top]
  norm_num

/-- Average out Ben, then pass to Ada's random quotient. -/
def average : 𝓛₊ RandomOpens := (innerIntegral randomValuation payout.toLower).pullback randomMap

theorem average_integral : (∫ₗ average ∂randomValuation) = 1 := by
  rw [average, layerIntegral_pullback cantorValuation _ _ randomValuation_map,
    layerIntegral_innerIntegral, expectation]

private theorem spike (k n : ℕ) (h : k ≤ n) : randomMap (block n).elt ≤ average.above k := by
  rw [average, pullback_above]
  apply randomMap.monotone
  intro x hx
  apply (dirac_above_iff (Reals.C.opensPoint x) _ (Nat.cast_nonneg k)).mpr
  rw [Rat.cast_natCast, ENNReal.ofReal_natCast, layerIntegral_innerIntegral, payout_integral]
  have big : k < 2 ^ (n + 1) := by
    exact lt_trans (Nat.lt_succ_of_le h) Nat.lt_two_pow_self
  refine lt_of_lt_of_le ?_ (le_tsum (fun i =>
    (2 : ℝ≥0∞) ^ (i + 1) * dirac (Reals.C.opensPoint x) (block i).elt) n)
  rw [dirac_apply, ite_eq_left (show Reals.C.opensPoint x (block n).elt from hx), mul_one]
  exact_mod_cast big


/-- However late the chosen block, some positive-mass cylinder inside
any nonempty open can force that block to be all tails. -/
private theorem late_block (U : Coins) (x : ℕ → Bool) (hx : x ∈ U) (k : ℕ) :
    ∃ n ≥ k, 0 < cantorValuation (U ⊓ (block n).elt) := by
  obtain ⟨s, u, hu, hs⟩ := isOpen_pi_iff.mp U.isOpen _ hx
  let n := s.sup id + k + 1
  let t := Finset.Ico n (n + (n + 1 + (n + 1)))
  let w := fun i => if i ∈ s then x i else false
  have le : (cylinder (s ∪ t) w).elt ≤ U ⊓ (block n).elt := by
    intro y hy
    rw [mem_cylinder] at hy
    constructor
    · apply hs
      intro i hi
      rw [hy i (Finset.mem_union_left _ hi), show w i = x i from ite_eq_left hi]
      exact (hu i hi).2
    · change y ∈ (block n).elt
      rw [block, mem_cylinder]
      intro i hi
      have hni := (Finset.mem_Ico.mp hi).1
      have hnot : i ∉ s := fun e => by
        have hle : i ≤ s.sup id := Finset.le_sup (f := id) e
        unfold n at hni
        omega
      exact (hy i (Finset.mem_union_right _ hi)).trans (ite_eq_right hnot)
  refine ⟨n, by unfold n; omega, lt_of_lt_of_le ?_ (cantorValuation.mono le)⟩
  rw [cylinder_probability]
  exact pos_iff_ne_zero.mpr (pow_ne_zero _ (ENNReal.inv_ne_zero.mpr (by norm_num)))

/-- Every threshold is dense on the random quotient. -/
theorem dense_tail (k : ℕ) (V : RandomOpens) (h : average.above k ⊓ V = ⊥) : V = ⊥ := by
  induction V using SigmaSublocale.Quotient.inductionOn
  rename_i U
  change average.above k ⊓ randomMap U = ⊥ at h
  change randomMap U = ⊥
  suffices U = ⊥ by rw [this, randomMap.map_bot]
  apply bot_unique
  intro x hx
  obtain ⟨n, hn, hp⟩ := late_block U x hx k
  have hz : randomMap (U ⊓ (block n).elt) = ⊥ := by
    rw [randomMap.map_inf, inf_comm]
    exact bot_unique ((inf_le_inf_right _ (spike k n hn)).trans h.le)
  rw [← randomValuation_map, hz, randomValuation.map_bot] at hp
  exact hp.false

theorem closed_cover : SigmaSublocale.iSup (boundedPatch average) = ⊤ :=
  boundedPatch_cover randomValuation randomValuation_faithful (by rw [average_integral]; simp)

/-- Even the first nonempty bounded open is impossible. -/
theorem no_open_cover : ¬ average.LocallyBounded := by
  rintro ⟨U, he, hd⟩
  have e : U = fun _ => ⊥ := funext fun n => dense_tail n (U n) (hd n)
  rw [e, σSup_const] at he
  exact bot_ne_top he

theorem integrable : LayerIntegrable (cantorValuation ⊗ᵥ randomValuation) payout.toC := by
  rw [LayerIntegrable, abs_nonnegFunction, expectation]
  exact ENNReal.one_ne_top

/-- The signed inner integral of a continuous, absolutely integrable
real payoff can lack any continuous representative even on Ran. -/
theorem no_representative (G : Reals.C RandomOpens) :
    ¬ ((signedInnerIntegral integrable).toRandom opens_isFitted).Represents G := by
  let p : IntegrablePair randomValuation :=
    ⟨average, 0, by rw [average_integral]; simp, by simp⟩
  have hp : Reals.C.posPart payout.toC = payout.toC := Reals.C.AnLE'.antisymm
    (Reals.C.AnLE'.max_le (Reals.C.AnLE'.rfl _) payout.nonneg)
    (Reals.C.AnLE'_self_posPart _)
  have hn : Reals.C.negPart payout.toC = 0 := by
    have h : payout.toC = Reals.C.posPart payout.toC - Reals.C.negPart payout.toC :=
      Reals.C.self_eq_posPart_sub_negPart _
    rwa [hp, eq_comm, sub_eq_self] at h
  have e : integrable.parts.inner.pullback randomMap randomValuation_map = p := by
    apply IntegrablePair.ext
    · have he : NonnegFunction.posPart payout.toC = payout := NonnegFunction.ext hp
      change (innerIntegral randomValuation (NonnegFunction.posPart payout.toC).toLower).pullback
        randomMap = average
      rw [he]; rfl
    · have he : NonnegFunction.negPart payout.toC = 0 := NonnegFunction.ext hn
      change (innerIntegral randomValuation (NonnegFunction.negPart payout.toC).toLower).pullback
        randomMap = 0
      have hz : (𝟙ₒ (⊥ : Coins ⊗σ RandomOpens)) = 0 := by
        ext q
        rw [indicator_above, zero_above]
        split_ifs <;> rfl
      rw [he, NonnegFunction.toLower_zero, ← hz, innerIntegral_indicator, sectionMass_bot,
        pullback_zero]
  change ¬ (SignedLayer.mk
    (integrable.parts.inner.pullback randomMap randomValuation_map)).Represents G
  rw [e]
  intro h
  exact no_open_cover (locallyBounded_of_separated randomValuation_faithful p.pos_fin
    (p.separated_of_rep randomValuation_faithful rfl h))

/-- Boundedness alone still does not supply lower rays. The indicator of
a dense proper threshold open is bounded by one but has no real lift. -/
theorem bounded_obstruction :
    (𝟙ₒ (average.above 2)).LocallyBounded ∧
      ¬ ∃ F : NonnegFunction RandomOpens, F.toLower = 𝟙ₒ (average.above 2) := by
  constructor
  · refine ⟨fun n => if n = 1 then ⊤ else ⊥, top_unique ?_, ?_⟩
    · exact le_σSup (fun n : ℕ => if n = 1 then (⊤ : RandomOpens) else ⊥) 1
    · intro n
      by_cases h : n = 1
      · subst n; simp [indicator_above]
      · simp [h]
  · rintro ⟨F, he⟩
    have hs := separatedCuts_toLower F
    rw [he] at hs
    obtain ⟨V, hd, hc⟩ := hs 0 (1/2) (by norm_num)
    norm_num [indicator_above] at hd hc
    have hv := dense_tail 2 V (by simpa using hd)
    rw [hv, sup_bot_eq] at hc
    have hb := layerIntegral_markov randomValuation average 2
    rw [hc, IsProbabilityValuation.measure_top, average_integral] at hb
    norm_num at hb

end
end CantorSpace.RareBlocks
