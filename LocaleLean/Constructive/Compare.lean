/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Constructive.Located

/-! # Comparison with the classical definitions

A finite `SigmaValuation` gives a `LowerValuation` with the same values
(`LowerValuation.ofSigma`). For it, the constructive notions mean what they
should: "less than full" is `μ U ≠ μ ⊤`, a sublocale is null exactly when its outer
measure is zero, the random part is `Random.ran μ`, and exits by strategies are the
classical exits. This file is classical and uses choice.
-/

open scoped ENNReal
open SigmaCompleteLattice SigmaSublocale

namespace Constructive
namespace LowerReal

/-- The lower real of a nonnegative real number. -/
noncomputable def ofReal (r : ℝ) (hr : 0 ≤ r) : LowerReal where
  lt n k := (k : ℝ) < r * 2 ^ n
  down h le := lt_of_le_of_lt (by exact_mod_cast le) h
  scale {n k} := by
    push_cast
    rw [pow_succ]
    constructor <;> intro h <;> linarith
  round {n k} h := by
    obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (1 / (r * 2 ^ n - k)) (one_lt_two (α := ℝ))
    refine ⟨m, ?_⟩
    rw [div_lt_iff₀ (by linarith)] at hm
    push_cast
    rw [pow_add]
    nlinarith
  neg n := by
    have : 0 ≤ r * 2 ^ n := by positivity
    push_cast
    linarith

theorem ofReal_lt {r : ℝ} {hr : 0 ≤ r} {n : ℕ} {k : ℤ} :
    (ofReal r hr).lt n k ↔ (k : ℝ) < r * 2 ^ n := Iff.rfl

theorem ofReal_le {r s : ℝ} {hr : 0 ≤ r} {hs : 0 ≤ s} : ofReal r hr ≤ ofReal s hs ↔ r ≤ s := by
  constructor
  · intro h
    by_contra! lt
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (1 / (r - s)) (one_lt_two (α := ℝ))
    rw [div_lt_iff₀ (by linarith)] at hn
    have k := h n ⌈s * 2 ^ n⌉ (by
      rw [ofReal_lt]
      have := Int.ceil_lt_add_one (s * 2 ^ n)
      nlinarith)
    exact absurd (Int.le_ceil (s * 2 ^ n)) (not_le.mpr k)
  · exact fun h n k (l : (k : ℝ) < r * 2 ^ n) => l.trans_le (by gcongr)

theorem ofReal_add {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    ofReal r hr + ofReal s hs = ofReal (r + s) (add_nonneg hr hs) := by
  apply le_antisymm
  · rintro n k ⟨m, a, b, ha, hb, e⟩
    rw [ofReal_lt] at ha hb ⊢
    have e' : (k : ℝ) * 2 ^ m ≤ a + b := by exact_mod_cast e
    rw [pow_add] at ha hb
    have : (k : ℝ) * 2 ^ m < (r + s) * 2 ^ n * 2 ^ m := by nlinarith
    exact lt_of_mul_lt_mul_right this (by positivity)
  · intro n k h
    rw [ofReal_lt] at h
    obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (2 / ((r + s) * 2 ^ n - k)) (one_lt_two (α := ℝ))
    rw [div_lt_iff₀ (by linarith)] at hm
    refine ⟨m, ⌈r * 2 ^ (n + m)⌉ - 1, ⌈s * 2 ^ (n + m)⌉ - 1, ?_, ?_, ?_⟩
    · rw [ofReal_lt]
      push_cast
      linarith [Int.ceil_lt_add_one (r * 2 ^ (n + m))]
    · rw [ofReal_lt]
      push_cast
      linarith [Int.ceil_lt_add_one (s * 2 ^ (n + m))]
    · have e : (k : ℝ) * 2 ^ m ≤ ((⌈r * 2 ^ (n + m)⌉ - 1 + (⌈s * 2 ^ (n + m)⌉ - 1) : ℤ) : ℝ) := by
        have h1 := Int.le_ceil (r * 2 ^ (n + m))
        have h2 := Int.le_ceil (s * 2 ^ (n + m))
        have h3 : (r + s) * 2 ^ (n + m) = (r + s) * 2 ^ n * 2 ^ m := by rw [pow_add]; ring
        push_cast
        nlinarith
      exact_mod_cast e

end LowerReal

namespace LowerValuation
variable {X ι : Type*} [SigmaFrame X] (μ : SigmaValuation X) [SigmaValuation.IsFiniteValuation μ]

theorem value_ne_top (U : X) : μ U ≠ ⊤ := SigmaValuation.measure_ne_top μ U

/-- A finite valuation, with its values seen from below. -/
noncomputable def ofSigma : LowerValuation X where
  toFun U := .ofReal (μ U).toReal ENNReal.toReal_nonneg
  map_bot' := by
    rw [LowerReal.ofReal_lt, SigmaValuation.map_bot]
    simp
  mono' h := LowerReal.ofReal_le.mpr
    (ENNReal.toReal_mono (value_ne_top μ _) (μ.mono h))
  modular' U V := by
    rw [LowerReal.ofReal_add, LowerReal.ofReal_add]
    congr 1
    rw [← ENNReal.toReal_add (value_ne_top μ _) (value_ne_top μ _), μ.modular,
      ENNReal.toReal_add (value_ne_top μ _) (value_ne_top μ _)]
  cont' f up n k h := by
    by_contra! all
    have p : (0 : ℝ) < 2 ^ n := by positivity
    have bound (i : ℕ) : (μ (f i)).toReal ≤ k / 2 ^ n := by
      rw [le_div_iff₀ p]
      exact not_lt.mp (all i)
    have le : μ (σSup f) ≤ ENNReal.ofReal (k / 2 ^ n) := by
      rw [μ.σcontinuous (monotone_nat_of_le_succ up)]
      exact iSup_le fun i => (ENNReal.le_ofReal_iff_toReal_le (value_ne_top μ _)
        (ENNReal.toReal_nonneg.trans (bound i))).mpr (bound i)
    have l := ENNReal.toReal_le_of_le_ofReal (ENNReal.toReal_nonneg.trans (bound 0)) le
    rw [le_div_iff₀ p] at l
    exact absurd h (not_lt.mpr l)

theorem ofSigma_lt {U : X} {n : ℕ} {k : ℤ} :
    (ofSigma μ U).lt n k ↔ (k : ℝ) < (μ U).toReal * 2 ^ n := Iff.rfl

theorem ofSigma_le {U V : X} : ofSigma μ U ≤ ofSigma μ V ↔ μ U ≤ μ V :=
  (LowerReal.ofReal_le (hr := ENNReal.toReal_nonneg) (hs := ENNReal.toReal_nonneg)).trans
    (ENNReal.toReal_le_toReal (value_ne_top μ _) (value_ne_top μ _))

theorem ofSigma_finite : (ofSigma μ).Finite :=
  ⟨⌈(μ ⊤).toReal⌉, by rw [ofSigma_lt, pow_zero, mul_one, not_lt]; exact Int.le_ceil _⟩

theorem full_ofSigma {U : X} : Full (ofSigma μ) U ↔ μ U = μ ⊤ :=
  (ofSigma_le μ).trans ⟨fun h => le_antisymm (μ.le_map_top U) h, fun h => h.ge⟩

theorem lessThanFull_ofSigma {U : X} : LessThanFull (ofSigma μ) U ↔ μ U ≠ μ ⊤ := by
  refine ⟨fun h e => h.not_full ((full_ofSigma μ).mpr e), fun h => ?_⟩
  by_contra none
  refine h ((full_ofSigma μ).mp fun n k ht => ?_)
  by_contra hU
  exact none ⟨n, k, hU, ht⟩

theorem small_ofSigma {n : ℕ} {U : X} : Small (ofSigma μ) n U ↔ μ U ≤ (2 ^ n)⁻¹ := by
  rw [Small, ofSigma_lt, not_lt, Int.cast_one, ← le_div_iff₀ (by positivity),
    ← ENNReal.le_ofReal_iff_toReal_le (value_ne_top μ _) (by positivity), one_div,
    ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num)]
  norm_num

/-- **Null means outer measure zero.** -/
theorem null_ofSigma {Z : SigmaSublocale X} : Null (ofSigma μ) Z ↔ μ.outerSub Z = 0 := by
  constructor
  · intro h
    refine le_zero_iff.mp (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_)
    obtain ⟨n, hn⟩ := ENNReal.exists_inv_two_pow_lt (ENNReal.coe_ne_zero.mpr hε.ne')
    obtain ⟨U, le, small⟩ := h n
    rw [zero_add]
    refine (SigmaValuation.outerSub_le_of_le μ le).trans (((small_ofSigma μ).mp small).trans ?_)
    rw [ENNReal.inv_pow]
    exact hn.le
  · intro h n
    have lt : μ.outerSub Z < (2 ^ n)⁻¹ := by rw [h]; simp
    change ⨅ U, ⨅ _ : (OpenFilter.neighFilter Z).mem U, μ U < _ at lt
    obtain ⟨U, lt⟩ := iInf_lt_iff.mp lt
    obtain ⟨le, lt⟩ := iInf_lt_iff.mp lt
    exact ⟨U, le, (small_ofSigma μ).mpr lt.le⟩

/-- **The random part is the one defined by Simpson.** -/
theorem ran_ofSigma (fit : IsFitted X) : ran (ofSigma μ) (ofSigma_finite μ) = Random.ran μ := by
  apply le_antisymm <;> refine fit _ _ fun U hU => ?_
  · exact (ran_le_openSub_iff _).mpr
      ((full_ofSigma μ).mpr ((Random.ran_le_openSub_iff μ fit U).mp hU))
  · exact (Random.ran_le_openSub_iff μ fit U).mpr
      ((full_ofSigma μ).mp ((ran_le_openSub_iff _).mp hU))

/-- **Leaving by a strategy is the classical exit condition.** -/
theorem exits_ofSigma (fit : IsFitted X) {a : ι → X →σ X} {U : X} :
    Exits (ofSigma μ) a U ↔ ⨅ s : Finset ι, μ (s.inf fun i => a i U) = 0 := by
  have k := SigmaValuation.outerSub_core (μ := μ) (a := a) fit U (value_ne_top μ ⊤)
  rw [openSub_top, inf_top_eq] at k
  simp only [top_inf_eq] at k
  rw [← null_core_iff, null_ofSigma, k]

end LowerValuation
end Constructive
