/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.NoAlarm

/-! # Sampling a certificate for an open event

Number the disjoint certificates for U starting at 1. Ben's first head
selects certificate m with probability 2⁻ᵐ. Pay 2ᵐ if Ada has that
certificate. This continuous game has inner integral exactly 𝟙ₒ U.
-/

namespace CantorSpace
open LocaleLean LocaleLean.Integration SigmaCompleteLattice SigmaValuation
open SigmaFrame SigmaFrame.Tensor
open scoped LocaleIntegral ENNReal
noncomputable section

/-- Assign the first available certificate, avoiding double counting. -/
theorem disjoint_certificates {X : Type*} [SigmaFrame X] (C : ℕ → Clopen X) :
    ∃ D : ℕ → Clopen X, σSup (fun n => (D n).elt) = σSup (fun n => (C n).elt) ∧
      Pairwise (fun i j => Disjoint (D i).elt (D j).elt) := by
  let S := fun n => (Finset.range n).sup C
  let D := fun n => C n ⊓ (S n)ᶜ
  let c := fun n => (C n).elt
  let d := fun n => (D n).elt
  have hs (n : ℕ) : (S n).elt = partialSup c n := by
    induction n with
    | zero => rw [partialSup_zero]; simp [S]
    | succ n ih =>
      rw [partialSup_succ, show S (n+1) = C n ⊔ S n by
        simp [S, Finset.range_add_one, Finset.sup_insert]]
      change (C n).elt ⊔ (S n).elt = _
      rw [ih]
  have hd (n : ℕ) : d n = c n ⊓ (S n).compl := rfl
  have disj {i j : ℕ} (h : i < j) : Disjoint (d i) (d j) := by
    rw [hd i, hd j]
    exact (S j).isCompl'.disjoint.mono
      (inf_le_left.trans (by rw [hs]; exact le_partialSup c h)) inf_le_right
  refine ⟨D, ?_, fun i j h => (lt_or_gt_of_ne h).elim disj (fun e => (disj e).symm)⟩
  have e (n : ℕ) : partialSup d n = partialSup c n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [partialSup_succ, partialSup_succ, ih, hd, ← hs, sup_comm, sup_inf_left,
        (S n).isCompl'.sup_eq_top, inf_top_eq, sup_comm]
  exact (σSup_eq_σSup_partialSup d).trans
    ((congrArg σSup (funext e)).trans (σSup_eq_σSup_partialSup c).symm)

namespace RandomTicket
open RareBlocks
local instance : DecidableEq RandomOpens := Classical.typeDecidableEq _

def table (D : ℕ → Clopen RandomOpens) : PartitionSteps (RandomOpens ⊗σ RandomOpens) where
  V n := tmul ⊤ (cell n)
  U n := tmul (D n).elt (cell n)
  W n := tmul (D n).compl (cell n)
  c n := 2 ^ (n + 1)
  cover := by rw [← tmul_σSup_right, cells_cover, tmul_top]
  disj := by
    intro i j h
    apply disjoint_iff.mpr
    rw [tmul_inf_tmul, cell, cell, ← randomMap.map_inf, (firstHeads_disjoint h).eq_bot,
      randomMap.map_bot, tmul_bot_right]
  split_cell n := by rw [← tmul_sup_left, (D n).isCompl'.sup_eq_top]
  separate n := by rw [tmul_inf_tmul, (D n).isCompl'.inf_eq_bot, tmul_bot_left]

theorem average_indicator (U : RandomOpens) :
    ∃ F : NonnegFunction (RandomOpens ⊗σ RandomOpens),
      innerIntegral randomValuation F.toLower = 𝟙ₒ U := by
  obtain ⟨C, hc⟩ := random_clopen_cover U
  obtain ⟨D, hd, disj⟩ := disjoint_certificates C
  obtain ⟨F, hf⟩ := (table D).continuous
  refine ⟨F, ?_⟩
  symm
  apply eq_of_layerValuation_eq randomValuation randomValuation_faithful
  · rw [layerIntegral_indicator]; exact randomValuation.measure_ne_top _
  apply SigmaValuation.ext
  intro V
  rw [layerValuation_indicator, restrict_apply, inf_comm, ← restrict_apply, ← hc, ← hd,
    countably_additive _ disj, layerValuation_apply, layerIntegral_innerIntegral, hf,
    (table D).integral]
  apply tsum_congr
  intro n
  simp only [table, cell, prod_tmul, randomValuation_map, firstHeads_probability,
    Rat.cast_pow, Rat.cast_ofNat, ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2),
    ENNReal.ofReal_ofNat]
  rw [mul_left_comm, ← mul_pow, ENNReal.mul_inv_cancel (by norm_num) (by norm_num),
    one_pow, mul_one]

/-- Subtract two sampled tickets. The actual negative part of the net
payoff is bounded by the cost of the second ticket. -/
theorem sample_pair (p : IntegrablePair randomValuation)
    (hp : ∃ V, p.pos = 𝟙ₒ V) (hn : ∃ W, p.neg = 𝟙ₒ W) :
    ∃ F : Reals.C (RandomOpens ⊗σ RandomOpens),
      ∃ h : LayerIntegrable (randomValuation ⊗ᵥ randomValuation) F,
        signedInnerIntegral h = SignedLayer.mk p ∧
        (∫ₗ (NonnegFunction.negPart F).toLower ∂(randomValuation ⊗ᵥ randomValuation)) ≤
          ∫ₗ p.neg ∂randomValuation := by
  obtain ⟨V, hv⟩ := hp
  obtain ⟨W, hw⟩ := hn
  obtain ⟨A, ha⟩ := average_indicator V
  obtain ⟨B, hb⟩ := average_indicator W
  rw [← hv] at ha
  rw [← hw] at hb
  let q : IntegrablePair (randomValuation ⊗ᵥ randomValuation) :=
    ⟨A.toLower, B.toLower,
      by rw [← layerIntegral_innerIntegral, ha]; exact p.pos_fin,
      by rw [← layerIntegral_innerIntegral, hb]; exact p.neg_fin⟩
  obtain ⟨h, eq⟩ := q.represents_sub A B rfl rfl
  refine ⟨_, h, ?_, ?_⟩
  · change (SignedLayer.mk h.parts).inner = _
    rw [eq, SignedLayer.inner_mk]
    exact congrArg SignedLayer.mk (IntegrablePair.ext ha hb)
  · rw [← hb, layerIntegral_innerIntegral]
    apply layerIntegral_mono
    apply NonnegFunction.toLower_le_iff.mpr
    apply Reals.C.AnLE'.max_le _ B.nonneg
    change Reals.C.AnLE' (-(A.toC - B.toC)) B.toC
    rw [neg_sub]
    have e : Reals.C.AnLE' (B.toC - A.toC) (B.toC - 0) :=
      (Reals.C.AnLE'.rfl B.toC).sub A.nonneg
    rwa [sub_zero] at e

/-- The expected losses of continuous implementations of the no-alarm
prize have infimum zero. No implementation attains it. -/
theorem no_alarm_game {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ F : Reals.C (RandomOpens ⊗σ RandomOpens),
      ∃ h : LayerIntegrable (randomValuation ⊗ᵥ randomValuation) F,
        signedInnerIntegral h = NoAlarm.prize ∧
        0 < (∫ₗ (NonnegFunction.negPart F).toLower ∂(randomValuation ⊗ᵥ randomValuation)) ∧
        (∫ₗ (NonnegFunction.negPart F).toLower ∂(randomValuation ⊗ᵥ randomValuation)) < ε := by
  obtain ⟨C, hc⟩ := random_clopen_cover NoAlarm.alarm
  obtain ⟨p, hp, hl, hv, hw⟩ := closedIndicator_small_loss randomValuation _ C hc hε
  obtain ⟨F, h, eq, le⟩ := sample_pair p hv hw
  have he : signedInnerIntegral h = NoAlarm.prize := eq.trans hp
  exact ⟨F, h, he, NoAlarm.game_loss_pos h he, le.trans_lt hl⟩

end RandomTicket
end
end CantorSpace
