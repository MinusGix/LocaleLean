/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.L1Representation
import LocaleLean.Integration.PartitionSteps

/-! # Converse Fubini on a clopen-generated σ-frame

An auxiliary factor carrying disjoint first-head events samples one
term of a clopen series. Testing over arbitrary restricted valuations
identifies the conditional average, without a choice of points. Taking
differences gives a continuous implementation of every signed class.
-/

open scoped LocaleIntegral ENNReal
namespace LocaleLean.Integration
open SigmaFrame SigmaFrame.Tensor SigmaValuation LowerFunction Reals
open SigmaCompleteLattice
noncomputable section
universe u
variable {X Y : Type u} [SigmaFrame X] [SigmaFrame Y]
  {μ : SigmaValuation X} {ν : SigmaValuation Y}

/-- A geometric distribution presented by a countable open partition. -/
structure GeometricTickets (ν : SigmaValuation Y) where
  cell : ℕ → Y
  cover : σSup cell = ⊤
  disjoint : Pairwise (fun i j => Disjoint (cell i) (cell j))
  mass : ∀ i, ν (cell i) = (2⁻¹ : ℝ≥0∞) ^ (i+1)

variable [DecidableEq X] [DecidableEq Y]

namespace GeometricTickets
variable (t : GeometricTickets ν)

def game (c : ℕ → ℚ) (D : ℕ → Clopen X) : PartitionSteps (X ⊗σ Y) where
  V n := tmul ⊤ (t.cell n)
  U n := tmul (D n).elt (t.cell n)
  W n := tmul (D n).compl (t.cell n)
  c n := c n * 2 ^ (n + 1)
  cover := by rw [← tmul_σSup_right, t.cover, tmul_top]
  disj := by
    intro i j h
    apply disjoint_iff.mpr
    rw [tmul_inf_tmul, (t.disjoint h).eq_bot, tmul_bot_right]
  split_cell n := by rw [← tmul_sup_left, (D n).isCompl'.sup_eq_top]
  separate n := by rw [tmul_inf_tmul, (D n).isCompl'.inf_eq_bot, tmul_bot_left]

theorem integral_game (c : ℕ → ℚ) (D : ℕ → Clopen X) (hc : ∀ n, 0 < c n)
    (ρ : SigmaValuation X) :
    (∫ₗ (t.game c D).lower ∂(ρ ⊗ᵥ ν)) =
      ∫ₗ LowerSeries.total (fun n => step (c n) (D n).elt) ∂ρ := by
  rw [PartitionSteps.integral, LowerSeries.integral]
  apply tsum_congr
  intro n
  simp only [game, prod_tmul, t.mass, Rat.cast_mul, Rat.cast_pow, Rat.cast_ofNat,
    ENNReal.ofReal_mul (by exact_mod_cast (hc n).le : (0 : ℝ) ≤ c n),
    ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat, layerIntegral_step]
  rw [mul_assoc, mul_left_comm (2 ^ (n + 1) : ℝ≥0∞) (ρ _), ← mul_pow,
    ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_pow, mul_one]

include t in
/-- A single payoff works simultaneously for *every* base valuation,
even when its expectation is infinite. -/
theorem realize (base : ClopenGenerated X) (f : 𝓛₊ X) :
    ∃ F : NonnegFunction (X ⊗σ Y), ∀ ρ : SigmaValuation X,
      (∫ₗ F.toLower ∂(ρ ⊗ᵥ ν)) = ∫ₗ f ∂ρ := by
  obtain ⟨c, D, hc, he⟩ := ClopenSeries.exists_series base f
  obtain ⟨F, hF⟩ := (t.game c D).continuous
  refine ⟨F, fun ρ => ?_⟩
  rw [hF, t.integral_game c D hc, ← he]
  rfl

include t in
theorem average [IsFiniteValuation μ] (base : ClopenGenerated X) (hμ : Random.IsFaithful μ)
    (f : 𝓛₊ X) (hf : (∫ₗ f ∂μ) ≠ ⊤) :
    ∃ F : NonnegFunction (X ⊗σ Y), innerIntegral ν F.toLower = f := by
  obtain ⟨F, h⟩ := t.realize base f
  refine ⟨F, (eq_of_layerValuation_eq μ hμ hf ?_).symm⟩
  apply SigmaValuation.ext
  intro U
  rw [layerValuation_apply, layerValuation_apply, layerIntegral_innerIntegral, h]

include t in
/-- The absolute cost of the net payoff is bounded by the cost of the
chosen accounts. The signed class requires no faithfulness assumption. -/
theorem realize_pair (base : ClopenGenerated X) (p : IntegrablePair μ) :
    ∃ F : C (X ⊗σ Y), ∃ h : LayerIntegrable (μ ⊗ᵥ ν) F,
      signedInnerIntegral h = SignedLayer.mk p ∧
      (∫ₗ (NonnegFunction.abs F).toLower ∂(μ ⊗ᵥ ν)) ≤ p.cost := by
  obtain ⟨A, ha⟩ := t.realize base p.pos
  obtain ⟨B, hb⟩ := t.realize base p.neg
  let q : IntegrablePair (μ ⊗ᵥ ν) :=
    ⟨A.toLower, B.toLower, by rw [ha]; exact p.pos_fin, by rw [hb]; exact p.neg_fin⟩
  obtain ⟨h, he⟩ := q.represents_sub A B rfl rfl
  refine ⟨_, h, ?_, ?_⟩
  · change (SignedLayer.mk h.parts).inner = _
    rw [he, SignedLayer.inner_mk, SignedLayer.mk_eq_iff]
    funext U
    simp only [IntegrablePair.integralOn, IntegrablePair.inner, q, layerValuation_apply,
      layerIntegral_innerIntegral, ha, hb]
  · have le : (NonnegFunction.abs (A.toC - B.toC)).toLower ≤
        ((NonnegFunction.abs A.toC).add (NonnegFunction.abs (-B.toC))).toLower := by
      rw [sub_eq_add_neg]
      exact NonnegFunction.toLower_le_iff.mpr (C.abs_add_AnLE' _ _)
    have en : NonnegFunction.abs (-B.toC) = B := by
      refine Eq.trans ?_ (abs_nonnegFunction B)
      apply NonnegFunction.ext
      rw [NonnegFunction.toC_abs, NonnegFunction.toC_abs, C.neg_def, C.abs_neg]
    apply (layerIntegral_mono _ le).trans
    rw [en, abs_nonnegFunction, NonnegFunction.toLower_add, layerIntegral_add, ha, hb]
    exact le_rfl

end GeometricTickets

namespace SignedLayer

theorem variation_le_payoff {F : C (X ⊗σ Y)} (h : LayerIntegrable (μ ⊗ᵥ ν) F) :
    (signedInnerIntegral h).variation ≤ ∫ₗ (NonnegFunction.abs F).toLower ∂(μ ⊗ᵥ ν) := by
  change (mk h.parts).inner.variation ≤ _
  exact (variation_inner_le _).trans (variation_parts h).le

/-- Every class is an average. The L¹ norm is the infimum of expected
absolute payoffs. -/
theorem converse_fubini (base : ClopenGenerated X) (t : GeometricTickets ν)
    (s : SignedLayer μ) {r : ℝ≥0∞} (hr : s.variation < r) :
    ∃ F : C (X ⊗σ Y), ∃ h : LayerIntegrable (μ ⊗ᵥ ν) F,
      signedInnerIntegral h = s ∧ (∫ₗ (NonnegFunction.abs F).toLower ∂(μ ⊗ᵥ ν)) < r := by
  obtain ⟨p, hp, hc⟩ := s.exists_cost_lt hr
  obtain ⟨F, h, he, le⟩ := t.realize_pair base p
  exact ⟨F, h, he.trans hp, le.trans_lt hc⟩

theorem variation_eq_inf_payoff (base : ClopenGenerated X) (t : GeometricTickets ν)
    (s : SignedLayer μ) :
    s.variation = ⨅ (F : C (X ⊗σ Y)) (h : LayerIntegrable (μ ⊗ᵥ ν) F)
      (_ : signedInnerIntegral h = s), ∫ₗ (NonnegFunction.abs F).toLower ∂(μ ⊗ᵥ ν) := by
  refine le_antisymm (le_iInf fun F => le_iInf fun h => le_iInf fun e => ?_) ?_
  · rw [← e]
    exact variation_le_payoff h
  · refine le_iInf₂ fun p hp => ?_
    obtain ⟨F, h, he, le⟩ := t.realize_pair base p
    exact (iInf_le_of_le F (iInf_le_of_le h (iInf_le _ (he.trans hp)))).trans le

/-- A strict budget suffices exactly when it exceeds the intrinsic norm. -/
theorem norm_lt_iff_game (base : ClopenGenerated X) (t : GeometricTickets ν)
    (s : SignedLayer μ) (r : ℝ) :
    ‖s‖ < r ↔ ∃ F : C (X ⊗σ Y), ∃ h : LayerIntegrable (μ ⊗ᵥ ν) F,
      signedInnerIntegral h = s ∧ (∫ₗ (NonnegFunction.abs F).toLower ∂(μ ⊗ᵥ ν)).toReal < r := by
  constructor
  · intro hr
    obtain ⟨F, h, e, lt⟩ := s.converse_fubini base t
      ((ENNReal.lt_ofReal_iff_toReal_lt s.variation_ne_top).mpr hr)
    exact ⟨F, h, e, ENNReal.toReal_lt_of_lt_ofReal lt⟩
  · rintro ⟨F, h, rfl, lt⟩
    exact lt_of_le_of_lt (ENNReal.toReal_mono h (variation_le_payoff h)) lt

/-- Partial integration maps open balls onto open balls. -/
theorem innerL_image_ball (base : ClopenGenerated X) (t : GeometricTickets ν) (r : ℝ) :
    innerL μ ν '' Metric.ball 0 r = Metric.ball 0 r := by
  ext s
  constructor
  · rintro ⟨p, hp, rfl⟩
    rw [Metric.mem_ball, dist_zero_right] at hp ⊢
    exact p.norm_inner_le.trans_lt hp
  · intro hs
    rw [Metric.mem_ball, dist_zero_right, norm_lt_iff_game base t] at hs
    obtain ⟨F, h, e, lt⟩ := hs
    refine ⟨mk h.parts, ?_, e⟩
    rwa [Metric.mem_ball, dist_zero_right, norm_eq, variation_parts]

end SignedLayer
end
end LocaleLean.Integration
