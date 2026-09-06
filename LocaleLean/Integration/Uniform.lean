/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.Estimates
import LocaleLean.Integration.Pullback
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Topology.Instances.RealVectorSpace

/-! # Integration of uniform limits of simple functions

The input function must admit a uniform simple approximation in the analytic
order. The valuation is a probability valuation. No points are used.
-/
universe u
namespace LocaleLean.Integration
open Reals SigmaValuation Filter
open scoped Topology ENNReal
variable {X Y : Type u} [SigmaFrame X] [SigmaFrame Y]

/-- Uniform approximation measured by every positive rational error bound. -/
def UniformlyApproximates (F : C X) (s : ℕ → C X) : Prop :=
  ∀ r : ℚ, 0 < r → ∃ N : ℕ, ∀ n ≥ N,
    C.AnLE' (C.abs (s n - F)) (C.ofReal (r : ℝ))

/-- The function admits rational simple approximations in the analytic uniform order. -/
def UniformSimple (F : C X) : Prop :=
  ∃ s : ℕ → C X, (∀ n, IsSimple (s n)) ∧ UniformlyApproximates F s

/-- A uniform error bound controls differences through a common center. -/
theorem uniform_error_triangle {F P Q : C X} {r t : ℚ}
    (hP : C.AnLE' (C.abs (P - F)) (C.ofReal (r : ℝ)))
    (hQ : C.AnLE' (C.abs (Q - F)) (C.ofReal (t : ℝ))) :
    C.AnLE' (C.abs (P - Q)) (C.ofReal ((r + t : ℚ) : ℝ)) := by
  have he : C.abs (F - Q) = C.abs (Q - F) := by
    rw [← neg_sub Q F]
    exact C.abs_neg (Q - F)
  have ht := (C.abs_add_AnLE' (P - F) (F - Q)).trans (hP.add (he ▸ hQ))
  change C.AnLE' (C.abs ((P - F) + (F - Q))) (C.ofReal (r : ℝ) + C.ofReal (t : ℝ)) at ht
  simpa only [sub_add_sub_cancel, ← C.ofReal_add, Rat.cast_add] using ht

/-- Probability simple integrals are Lipschitz for rational uniform bounds. -/
theorem abs_signedSimpleIntegral_sub_le_uniform (μ : SigmaValuation X)
    [IsProbabilityValuation μ] {P Q : C X} (hP : IsSimple P) (hQ : IsSimple Q)
    {r : ℚ} (hr : 0 ≤ r) (h : C.AnLE' (C.abs (P - Q)) (C.ofReal (r : ℝ))) :
    |signedSimpleIntegral μ P hP.integrable - signedSimpleIntegral μ Q hQ.integrable| ≤
      (r : ℝ) := by
  apply (abs_signedSimpleIntegral_sub_le μ hP.integrable hQ.integrable).trans
  have hm := simpleIntegral_mono μ (hP.sub hQ).isNonnegSimple_abs
    (IsNonnegSimple.ofRat hr) h
  rw [simpleIntegral_ofRat μ hr, IsProbabilityValuation.measure_top, mul_one] at hm
  have ht := ENNReal.toReal_mono ENNReal.ofReal_ne_top hm
  simpa only [ENNReal.toReal_ofReal (show (0 : ℝ) ≤ (r : ℝ) by exact_mod_cast hr)] using ht

/-- Uniform simple approximations have Cauchy integral sequences. -/
theorem UniformlyApproximates.cauchy_integrals (μ : SigmaValuation X)
    [IsProbabilityValuation μ] {F : C X} {s : ℕ → C X}
    (h : UniformlyApproximates F s) (hs : ∀ n, IsSimple (s n)) :
    CauchySeq (fun n => signedSimpleIntegral μ (s n) (hs n).integrable) := by
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  obtain ⟨r, hr, hrε⟩ := exists_rat_btwn (show (0 : ℝ) < ε / 2 by linarith)
  have hrQ : (0 : ℚ) < r := by exact_mod_cast hr
  obtain ⟨N, hN⟩ := h r hrQ
  refine ⟨N, fun m hm n hn => ?_⟩
  rw [Real.dist_eq]
  have hb := abs_signedSimpleIntegral_sub_le_uniform μ (hs m) (hs n)
    (add_nonneg hrQ.le hrQ.le) (uniform_error_triangle (hN m hm) (hN n hn))
  push_cast at hb
  exact hb.trans_lt (by linarith)

/-- Any two uniform simple approximations of the same function have the same integral limit. -/
theorem UniformlyApproximates.tendsto_integrals (μ : SigmaValuation X)
    [IsProbabilityValuation μ] {F : C X} {s t : ℕ → C X}
    (hs : ∀ n, IsSimple (s n)) (ht : ∀ n, IsSimple (t n))
    (hS : UniformlyApproximates F s) (hT : UniformlyApproximates F t) {a : ℝ}
    (ha : Tendsto (fun n => signedSimpleIntegral μ (t n) (ht n).integrable) atTop (𝓝 a)) :
    Tendsto (fun n => signedSimpleIntegral μ (s n) (hs n).integrable) atTop (𝓝 a) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨r, hr, hrε⟩ := exists_rat_btwn (show (0 : ℝ) < ε / 4 by linarith)
  have hrQ : (0 : ℚ) < r := by exact_mod_cast hr
  obtain ⟨N₁, h₁⟩ := hS r hrQ
  obtain ⟨N₂, h₂⟩ := hT r hrQ
  obtain ⟨N₃, h₃⟩ := Metric.tendsto_atTop.mp ha (ε / 2) (by linarith)
  refine ⟨max N₁ (max N₂ N₃), fun n hn => ?_⟩
  have hn₁ := (le_max_left N₁ (max N₂ N₃)).trans hn
  have hn₂ := (le_max_left N₂ N₃).trans ((le_max_right N₁ _).trans hn)
  have hn₃ := (le_max_right N₂ N₃).trans ((le_max_right N₁ _).trans hn)
  have hb := abs_signedSimpleIntegral_sub_le_uniform μ (hs n) (ht n)
    (add_nonneg hrQ.le hrQ.le) (uniform_error_triangle (h₁ n hn₁) (h₂ n hn₂))
  have hc := h₃ n hn₃
  rw [Real.dist_eq] at hc ⊢
  push_cast at hb
  exact (abs_sub_le _ _ _).trans_lt (by linarith)

/-- The integral limit exists for any function with uniform simple approximations. -/
theorem UniformSimple.exists_integral (μ : SigmaValuation X) [IsProbabilityValuation μ]
    {F : C X} (hF : UniformSimple F) : ∃ a : ℝ,
    ∀ (s : ℕ → C X) (hs : ∀ n, IsSimple (s n)), UniformlyApproximates F s →
      Tendsto (fun n => signedSimpleIntegral μ (s n) (hs n).integrable) atTop (𝓝 a) := by
  obtain ⟨t, ht, hT⟩ := hF
  obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete (hT.cauchy_integrals μ ht)
  exact ⟨a, fun s hs hS => hS.tendsto_integrals μ hs ht hT ha⟩

/-- Intrinsic integral of a uniformly simple-approximable function. -/
noncomputable def uniformIntegral (μ : SigmaValuation X) [IsProbabilityValuation μ]
    (F : C X) (hF : UniformSimple F) : ℝ := (hF.exists_integral μ).choose

theorem tendsto_uniformIntegral (μ : SigmaValuation X) [IsProbabilityValuation μ]
    {F : C X} (hF : UniformSimple F) {s : ℕ → C X} (hs : ∀ n, IsSimple (s n))
    (h : UniformlyApproximates F s) :
    Tendsto (fun n => signedSimpleIntegral μ (s n) (hs n).integrable)
      atTop (𝓝 (uniformIntegral μ F hF)) := (hF.exists_integral μ).choose_spec s hs h

/-- A simple function is its own constant uniform approximation. -/
theorem IsSimple.uniformSimple {F : C X} (hF : IsSimple F) : UniformSimple F := by
  refine ⟨fun _ => F, fun _ => hF, fun r hr => ⟨0, fun _ _ => ?_⟩⟩
  have hz := ((isNonnegSimple_iff (C.ofReal (r : ℝ) : C X)).mp
    (IsNonnegSimple.ofRat hr.le)).2
  simpa only [sub_self, C.zero_def, C.abs_ofReal, abs_zero] using hz

/-- Uniform integration extends the original signed simple integral. -/
theorem uniformIntegral_eq_simple (μ : SigmaValuation X) [IsProbabilityValuation μ]
    {F : C X} (hF : IsSimple F) :
    uniformIntegral μ F hF.uniformSimple = signedSimpleIntegral μ F hF.integrable := by
  have hu : UniformlyApproximates F (fun _ => F) := by
    intro r hr
    refine ⟨0, fun _ _ => ?_⟩
    have hz := ((isNonnegSimple_iff (C.ofReal (r : ℝ) : C X)).mp
      (IsNonnegSimple.ofRat hr.le)).2
    simpa only [sub_self, C.zero_def, C.abs_ofReal, abs_zero] using hz
  exact tendsto_nhds_unique (tendsto_uniformIntegral μ hF.uniformSimple (fun _ => hF) hu)
    tendsto_const_nhds

/-- Analytic uniform approximation is preserved by any σ-frame map. -/
theorem UniformlyApproximates.pullback {F : C X} {s : ℕ → C X}
    (hS : UniformlyApproximates F s) (h : X →σ Y) :
    UniformlyApproximates (C.pullback h F) (fun n => C.pullback h (s n)) := by
  intro r hr
  obtain ⟨N, hN⟩ := hS r hr
  refine ⟨N, fun n hn => ?_⟩
  have hb := hN n hn
  have hp : C.AnLE' (C.pullback h (C.abs (s n - F)))
      (C.pullback h (C.ofReal (r : ℝ))) :=
    ⟨C.pullback_anMono h hb.1, fun q => SigmaFrameHomClass.monotone h (hb.2 q)⟩
  rw [C.pullback_ofReal, C.abs_pullback] at hp
  change C.AnLE' (C.abs (h.comp (C.sub (s n) F))) _ at hp
  rw [C.comp_sub] at hp
  exact hp

theorem UniformSimple.pullback {F : C X} (hF : UniformSimple F) (h : X →σ Y) :
    UniformSimple (C.pullback h F) := by
  obtain ⟨s, hs, hS⟩ := hF
  exact ⟨fun n => C.pullback h (s n), fun n => (hs n).pullback h, hS.pullback h⟩

/-- Measure-preserving maps commute with integration of uniform simple limits. -/
theorem uniformIntegral_pullback (μ : SigmaValuation X) (ν : SigmaValuation Y)
    [IsProbabilityValuation μ] [IsProbabilityValuation ν]
    (h : X →σ Y) (hm : ∀ a, ν (h a) = μ a) {F : C X} (hF : UniformSimple F) :
    uniformIntegral ν (C.pullback h F) (hF.pullback h) = uniformIntegral μ F hF := by
  obtain ⟨s, hs, hS⟩ := hF
  have hFX : UniformSimple F := ⟨s, hs, hS⟩
  have ht := tendsto_uniformIntegral ν (hFX.pullback h) (fun n => (hs n).pullback h)
    (hS.pullback h)
  have he : (fun n => signedSimpleIntegral ν (C.pullback h (s n))
      ((hs n).pullback h).integrable) =
      (fun n => signedSimpleIntegral μ (s n) (hs n).integrable) := by
    funext n
    exact signedSimpleIntegral_pullback μ ν h hm (hs n).integrable
  rw [he] at ht
  exact tendsto_nhds_unique ht (tendsto_uniformIntegral μ hFX hs hS)

end LocaleLean.Integration
