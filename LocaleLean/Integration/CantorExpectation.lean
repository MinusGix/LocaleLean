/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.CantorApproximation
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Topology.Instances.RealVectorSpace
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.MetricSpace.Lipschitz

/-! # Continuous Cantor expectation by uniform approximation -/
namespace CantorSpace
open Reals TopologicalSpace LocaleLean.Integration Filter
open scoped Topology

theorem expectation_congr {P Q : C (Opens (ℕ → Bool))}
    (hP : IsSimple P) (hQ : IsSimple Q) (h : P = Q) : expectation P hP = expectation Q hQ := by
  subst Q
  rfl

theorem expectation_ofRat (q : ℚ) :
    expectation (C.ofReal (q : ℝ)) (IsSimple.ofRat q) = (q : ℝ) := by
  have he : (C.ofReal (q : ℝ) : C (Opens (ℕ → Bool))) =
      (q : ℝ) • (⊤ : Clopen (Opens (ℕ → Bool))).χ := by
    apply C.evaluate_ext
    intro x
    simp only [C.evaluate_ofReal, C.evaluate_smul, Clopen.evaluate_char]
    simp
  have h := expectation_rat_smul (IsSimple.char (⊤ : Clopen (Opens (ℕ → Bool)))) q
  rw [expectation_congr (IsSimple.ofRat q) (IsSimple.smul_char q ⊤) he, h]
  rw [expectation_char]
  simp [SigmaValuation.IsProbabilityValuation.measure_top]

/-- A pointwise upper bound bounds a simple expectation, even for a real bound. -/
theorem expectation_le_of_evaluate_le {P : C (Opens (ℕ → Bool))} (hP : IsSimple P)
    {r : ℝ} (h : ∀ x, C.evaluate P x ≤ r) : expectation P hP ≤ r := by
  apply le_of_forall_gt
  intro b hb
  obtain ⟨q, hrq, hqb⟩ := exists_rat_btwn hb
  have hm := signedSimpleIntegral_mono cantorValuation hP.integrable (IsSimple.ofRat q).integrable
    ((C.anLE'_iff_evaluate_le _ _).mpr (fun x => by
      rw [C.evaluate_ofReal]
      exact (h x).trans hrq.le))
  change expectation P hP ≤ expectation (C.ofReal (q : ℝ)) (IsSimple.ofRat q) at hm
  rw [expectation_ofRat] at hm
  exact hm.trans_lt hqb

/-- Uniform perturbations change a simple expectation by at most the same amount. -/
theorem abs_expectation_sub_le {P Q : C (Opens (ℕ → Bool))}
    (hP : IsSimple P) (hQ : IsSimple Q) {r : ℝ}
    (h : ∀ x, |C.evaluate P x - C.evaluate Q x| ≤ r) :
    |expectation P hP - expectation Q hQ| ≤ r := by
  have hu := expectation_le_of_evaluate_le (hP.sub hQ) (r := r) (fun x => by
    rw [C.evaluate_sub]; exact (abs_le.mp (h x)).2)
  have hl := expectation_le_of_evaluate_le (hQ.sub hP) (r := r) (fun x => by
    rw [C.evaluate_sub]; have := (abs_le.mp (h x)).1; linarith)
  change signedSimpleIntegral cantorValuation _ _ ≤ r at hu hl
  rw [signedSimpleIntegral_sub _ hP.integrable hQ.integrable] at hu
  rw [signedSimpleIntegral_sub _ hQ.integrable hP.integrable] at hl
  change expectation P hP - expectation Q hQ ≤ r at hu
  change expectation Q hQ - expectation P hP ≤ r at hl
  exact abs_le.mpr ⟨by linarith, hu⟩

/-- Uniform approximation in ordinary values, with one index working for all points. -/
def UniformlyApproximates (F : C (Opens (ℕ → Bool)))
    (s : ℕ → C (Opens (ℕ → Bool))) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ x, |C.evaluate (s n) x - C.evaluate F x| < ε

/-- Uniform simple approximations have Cauchy expectations. -/
theorem cauchySeq_expectation {F : C (Opens (ℕ → Bool))}
    {s : ℕ → C (Opens (ℕ → Bool))} (hs : ∀ n, IsSimple (s n))
    (h : UniformlyApproximates F s) : CauchySeq (fun n => expectation (s n) (hs n)) := by
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  obtain ⟨N, hN⟩ := h (ε / 3) (by positivity)
  refine ⟨N, fun m hm n hn => ?_⟩
  rw [Real.dist_eq]
  apply lt_of_le_of_lt (abs_expectation_sub_le (hs m) (hs n) (r := 2 * (ε / 3)) ?_) (by linarith)
  intro x
  calc |C.evaluate (s m) x - C.evaluate (s n) x| ≤
      |C.evaluate (s m) x - C.evaluate F x| +
        |C.evaluate F x - C.evaluate (s n) x| := abs_sub_le _ _ _
    _ ≤ 2 * (ε / 3) := by rw [abs_sub_comm (C.evaluate F x)]; linarith [hN m hm x, hN n hn x]

/-- Existence of a uniform simple approximation; coefficients come from rational prefix tables. -/
theorem exists_uniform_simple_approximation (F : C (Opens (ℕ → Bool))) :
    ∃ s : ℕ → C (Opens (ℕ → Bool)), (∀ n, IsSimple (s n)) ∧ UniformlyApproximates F s := by
  have ha := fun n : ℕ => exists_rational_prefix_approximation (C.evaluate F)
    (C.continuous_evaluate F) (ε := 1 / ((n : ℝ) + 1)) (by positivity)
  choose k q hq using ha
  refine ⟨fun n => prefixPayoff (k n) (q n), fun n => prefixPayoff_isSimple _ _, ?_⟩
  intro ε hε
  have ht := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (gt_mem_nhds hε)
  obtain ⟨N, hN⟩ := eventually_atTop.mp ht
  refine ⟨N, fun n hn x => ?_⟩
  rw [evaluate_prefixPayoff, abs_sub_comm]
  exact (hq n x).trans (hN n hn)

/-- Choose a uniform simple approximation supplied by rational prefix payoffs. -/
noncomputable def expectationApprox (F : C (Opens (ℕ → Bool))) : ℕ → C (Opens (ℕ → Bool)) :=
  (exists_uniform_simple_approximation F).choose

theorem expectationApprox_simple (F : C (Opens (ℕ → Bool))) (n : ℕ) :
    IsSimple (expectationApprox F n) := (exists_uniform_simple_approximation F).choose_spec.1 n

theorem expectationApprox_uniform (F : C (Opens (ℕ → Bool))) :
    UniformlyApproximates F (expectationApprox F) :=
  (exists_uniform_simple_approximation F).choose_spec.2

/-- The chosen table averages converge in the complete space of real numbers. -/
theorem exists_expectation_limit (F : C (Opens (ℕ → Bool))) :
    ∃ a : ℝ, Tendsto (fun n => expectation (expectationApprox F n) (expectationApprox_simple F n))
      atTop (𝓝 a) :=
  cauchySeq_tendsto_of_complete
    (cauchySeq_expectation (expectationApprox_simple F) (expectationApprox_uniform F))

/-- Expectation of a continuous pointfree Cantor function, defined by approximation. -/
noncomputable def continuousExpectation (F : C (Opens (ℕ → Bool))) : ℝ :=
  (exists_expectation_limit F).choose

theorem tendsto_expectationApprox (F : C (Opens (ℕ → Bool))) :
    Tendsto (fun n => expectation (expectationApprox F n) (expectationApprox_simple F n))
      atTop (𝓝 (continuousExpectation F)) := (exists_expectation_limit F).choose_spec

/-- Every uniform simple approximation converges to the same expectation. -/
theorem tendsto_expectation_of_uniform {F : C (Opens (ℕ → Bool))}
    {s : ℕ → C (Opens (ℕ → Bool))} (hs : ∀ n, IsSimple (s n))
    (h : UniformlyApproximates F s) :
    Tendsto (fun n => expectation (s n) (hs n)) atTop (𝓝 (continuousExpectation F)) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨N₁, h₁⟩ := h (ε / 4) (by positivity)
  obtain ⟨N₂, h₂⟩ := expectationApprox_uniform F (ε / 4) (by positivity)
  obtain ⟨N₃, h₃⟩ := Metric.tendsto_atTop.mp (tendsto_expectationApprox F) (ε / 2) (by positivity)
  refine ⟨max N₁ (max N₂ N₃), fun n hn => ?_⟩
  have hn₁ : N₁ ≤ n := (le_max_left _ _).trans hn
  have hn₂ : N₂ ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hn₃ : N₃ ≤ n := (le_max_right _ _).trans ((le_max_right _ _).trans hn)
  have hb := abs_expectation_sub_le (hs n) (expectationApprox_simple F n) (r := ε / 2) (fun x => by
    have ht := abs_sub_le (C.evaluate (s n) x) (C.evaluate F x)
      (C.evaluate (expectationApprox F n) x)
    rw [abs_sub_comm (C.evaluate F x)] at ht
    linarith [h₁ n hn₁ x, h₂ n hn₂ x])
  have hc := h₃ n hn₃
  rw [Real.dist_eq] at hc ⊢
  exact (abs_sub_le _ _ _).trans_lt (add_lt_add_of_le_of_lt hb hc) |>.trans_eq (by ring)

/-- The extension agrees with the original integral on every rational simple function. -/
theorem continuousExpectation_eq_simple {P : C (Opens (ℕ → Bool))} (hP : IsSimple P) :
    continuousExpectation P = expectation P hP := by
  have h : UniformlyApproximates P (fun _ => P) := by
    intro ε hε
    exact ⟨0, fun _ _ _ => by simpa only [sub_self, abs_zero] using hε⟩
  exact tendsto_nhds_unique (tendsto_expectation_of_uniform (fun _ => hP) h) tendsto_const_nhds

@[simp] theorem continuousExpectation_zero : continuousExpectation 0 = 0 := by
  rw [continuousExpectation_eq_simple IsSimple.zero, expectation_zero]

/-- Order bounds survive passage from the approximating simples to their limits. -/
theorem continuousExpectation_sub_le {F G : C (Opens (ℕ → Bool))} {r : ℝ}
    (h : ∀ x, C.evaluate F x - C.evaluate G x ≤ r) :
    continuousExpectation F - continuousExpectation G ≤ r := by
  apply le_of_forall_gt
  intro b hb
  obtain ⟨N₁, h₁⟩ := expectationApprox_uniform F ((b - r) / 3) (by positivity)
  obtain ⟨N₂, h₂⟩ := expectationApprox_uniform G ((b - r) / 3) (by positivity)
  have ht := (tendsto_expectationApprox F).sub (tendsto_expectationApprox G)
  have he : ∀ᶠ n in atTop,
      expectation (expectationApprox F n) (expectationApprox_simple F n) -
      expectation (expectationApprox G n) (expectationApprox_simple G n) ≤
        r + 2 * ((b - r) / 3) := by
    apply eventually_atTop.mpr
    refine ⟨max N₁ N₂, fun n hn => ?_⟩
    have hh := expectation_le_of_evaluate_le
      ((expectationApprox_simple F n).sub (expectationApprox_simple G n))
      (r := r + 2 * ((b - r) / 3)) (fun x => by
        rw [C.evaluate_sub]
        have ha := abs_lt.mp (h₁ n ((le_max_left _ _).trans hn) x)
        have hb := abs_lt.mp (h₂ n ((le_max_right _ _).trans hn) x)
        linarith [h x])
    change signedSimpleIntegral cantorValuation _ _ ≤ _ at hh
    rw [signedSimpleIntegral_sub _ (expectationApprox_simple F n).integrable
      (expectationApprox_simple G n).integrable] at hh
    exact hh
  have := le_of_tendsto ht he
  linarith

theorem continuousExpectation_mono {F G : C (Opens (ℕ → Bool))} (h : C.AnLE' F G) :
    continuousExpectation F ≤ continuousExpectation G := by
  have hh := continuousExpectation_sub_le (r := 0) (fun x =>
    sub_nonpos.mpr ((C.anLE'_iff_evaluate_le F G).mp h x))
  linarith

/-- The extension is Lipschitz for uniform error bounds. -/
theorem abs_continuousExpectation_sub_le {F G : C (Opens (ℕ → Bool))} {r : ℝ}
    (h : ∀ x, |C.evaluate F x - C.evaluate G x| ≤ r) :
    |continuousExpectation F - continuousExpectation G| ≤ r := by
  have hu := continuousExpectation_sub_le (fun x => (abs_le.mp (h x)).2)
  have hl := continuousExpectation_sub_le (F := G) (G := F) (r := r) (fun x => by
    have := (abs_le.mp (h x)).1; linarith)
  exact abs_le.mpr ⟨by linarith, hu⟩

@[simp] theorem continuousExpectation_ofReal (r : ℝ) : continuousExpectation (C.ofReal r) = r := by
  have hu := continuousExpectation_sub_le (F := C.ofReal r) (G := 0) (r := r) (by simp)
  have hl := continuousExpectation_sub_le (F := 0) (G := C.ofReal r) (r := -r) (by simp)
  rw [continuousExpectation_zero] at hu hl
  linarith

theorem continuousExpectation_add (F G : C (Opens (ℕ → Bool))) :
    continuousExpectation (F + G) = continuousExpectation F + continuousExpectation G := by
  have h : UniformlyApproximates (F + G)
      (fun n => expectationApprox F n + expectationApprox G n) := by
    intro ε hε
    obtain ⟨N₁, h₁⟩ := expectationApprox_uniform F (ε / 2) (by positivity)
    obtain ⟨N₂, h₂⟩ := expectationApprox_uniform G (ε / 2) (by positivity)
    refine ⟨max N₁ N₂, fun n hn x => ?_⟩
    simp only [C.evaluate_add]
    have ht := abs_add_le (C.evaluate (expectationApprox F n) x - C.evaluate F x)
      (C.evaluate (expectationApprox G n) x - C.evaluate G x)
    have he : C.evaluate (expectationApprox F n) x + C.evaluate (expectationApprox G n) x -
        (C.evaluate F x + C.evaluate G x) =
        (C.evaluate (expectationApprox F n) x - C.evaluate F x) +
        (C.evaluate (expectationApprox G n) x - C.evaluate G x) := by ring
    rw [he]
    linarith [h₁ n ((le_max_left _ _).trans hn) x, h₂ n ((le_max_right _ _).trans hn) x]
  have ht := tendsto_expectation_of_uniform
    (fun n => (expectationApprox_simple F n).add (expectationApprox_simple G n)) h
  change Tendsto (fun n => expectation (expectationApprox F n + expectationApprox G n) _)
    atTop (𝓝 (continuousExpectation (F + G))) at ht
  simp only [expectation_add (expectationApprox_simple F _) (expectationApprox_simple G _)] at ht
  exact tendsto_nhds_unique ht ((tendsto_expectationApprox F).add (tendsto_expectationApprox G))

/-- Real homogeneity follows from additivity and continuity in the scalar. -/
theorem continuousExpectation_smul (r : ℝ) (F : C (Opens (ℕ → Bool))) :
    continuousExpectation (r • F) = r * continuousExpectation F := by
  let A : ℝ →+ ℝ :=
    { toFun := fun t => continuousExpectation (t • F)
      map_zero' := by simp
      map_add' := fun a b => by rw [add_smul, continuousExpectation_add] }
  obtain ⟨M, hM⟩ := (isCompact_univ.image (C.continuous_evaluate F).abs).bddAbove
  have hbound : ∀ x, |C.evaluate F x| ≤ max M 0 := by
    intro x
    exact (hM (Set.mem_image_of_mem _ (Set.mem_univ x))).trans (le_max_left _ _)
  have hA : LipschitzWith ⟨max M 0, le_max_right _ _⟩ A := by
    apply LipschitzWith.of_dist_le_mul
    intro a b
    rw [Real.dist_eq, Real.dist_eq]
    change |continuousExpectation (a • F) - continuousExpectation (b • F)| ≤ max M 0 * |a - b|
    apply abs_continuousExpectation_sub_le
    intro x
    rw [C.evaluate_smul, C.evaluate_smul, ← sub_mul, abs_mul]
    simpa only [mul_comm] using mul_le_mul_of_nonneg_left (hbound x) (abs_nonneg (a - b))
  have ht := map_real_smul A hA.continuous r (1 : ℝ)
  change continuousExpectation ((r * 1) • F) = r * continuousExpectation ((1 : ℝ) • F) at ht
  simpa only [mul_one, one_smul] using ht

@[simp] theorem continuousExpectation_neg (F : C (Opens (ℕ → Bool))) :
    continuousExpectation (-F) = -continuousExpectation F := by
  simpa using continuousExpectation_smul (-1) F

theorem continuousExpectation_sub (F G : C (Opens (ℕ → Bool))) :
    continuousExpectation (F - G) = continuousExpectation F - continuousExpectation G := by
  rw [sub_eq_add_neg, continuousExpectation_add, continuousExpectation_neg]
  ring

/-- Package the extension as a real linear functional. -/
noncomputable def continuousExpectationLinear : C (Opens (ℕ → Bool)) →ₗ[ℝ] ℝ where
  toFun := continuousExpectation
  map_add' := continuousExpectation_add
  map_smul' r F := by simpa using continuousExpectation_smul r F

/-- Prefix payoff expectations remain the uniform averages of their tables. -/
theorem continuousExpectation_prefixPayoff (n : ℕ) (q : (Fin n → Bool) → ℚ) :
    continuousExpectation (prefixPayoff n q) = (1 / 2 : ℝ) ^ n * ∑ w : Fin n → Bool, (q w : ℝ) := by
  rw [continuousExpectation_eq_simple (prefixPayoff_isSimple n q), expectation_prefixPayoff]

/-- Uniform limits of continuous functions preserve expectation. -/
theorem tendsto_continuousExpectation_of_uniform {F : C (Opens (ℕ → Bool))}
    {s : ℕ → C (Opens (ℕ → Bool))} (h : UniformlyApproximates F s) :
    Tendsto (fun n => continuousExpectation (s n)) atTop (𝓝 (continuousExpectation F)) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨N, hN⟩ := h (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn => ?_⟩
  rw [Real.dist_eq]
  exact (abs_continuousExpectation_sub_le (fun x => (hN n hn x).le)).trans_lt (by linarith)

/-- Any uniformly approximating sequence of prefix tables gives the same limit of averages. -/
theorem tendsto_prefixPayoff_averages (F : C (Opens (ℕ → Bool))) (k : ℕ → ℕ)
    (q : ∀ j, (Fin (k j) → Bool) → ℚ)
    (h : UniformlyApproximates F (fun j => prefixPayoff (k j) (q j))) :
    Tendsto (fun j => (1 / 2 : ℝ) ^ k j * ∑ w : Fin (k j) → Bool, (q j w : ℝ))
      atTop (𝓝 (continuousExpectation F)) := by
  simpa only [expectation_prefixPayoff] using
    tendsto_expectation_of_uniform (fun j => prefixPayoff_isSimple (k j) (q j)) h

/-- A table's uniform error bounds the error in its average. -/
theorem continuousExpectation_prefixPayoff_error (F : C (Opens (ℕ → Bool)))
    (n : ℕ) (q : (Fin n → Bool) → ℚ) {r : ℝ}
    (h : C.AnLE' (C.abs (F - prefixPayoff n q)) (C.ofReal r)) :
    |continuousExpectation F - (1 / 2 : ℝ) ^ n * ∑ w : Fin n → Bool, (q w : ℝ)| ≤ r := by
  have hh := (C.anLE'_iff_evaluate_le _ _).mp h
  simp only [C.evaluate_abs, C.evaluate_sub, C.evaluate_ofReal] at hh
  simpa only [continuousExpectation_prefixPayoff] using abs_continuousExpectation_sub_le hh

end CantorSpace
