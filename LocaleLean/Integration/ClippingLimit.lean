/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.Maximal

/-! # An integrable candidate limit without uniform integrability

As the cap rises the distance between two clipped tables is exactly
the increase of their norms. This passes to the fixed-cap limits.
Taking these limits in turn gives an integrable class even when the
original martingale fails to converge in norm.
-/

open scoped LocaleIntegral Topology
namespace LocaleLean.Integration
open SigmaValuation Filter
noncomputable section
variable {X : Type*} [SigmaFrame X] {μ : SigmaValuation X} [IsFiniteValuation μ]

namespace Observation

private theorem clip_abs_gap {K : ℝ} (h : 0 ≤ K) (x : ℝ) :
    |x - clip K x| + |clip K x| = |x| := by
  unfold clip
  rcases le_total K x with hx | hx
  · rw [min_eq_left hx, max_eq_right (by linarith : -K ≤ K),
      abs_of_nonneg (sub_nonneg.mpr hx), abs_of_nonneg h, abs_of_nonneg (h.trans hx)]
    ring
  rw [min_eq_right hx]
  rcases le_total x (-K) with e | e
  · rw [max_eq_left e, abs_of_nonpos (sub_nonpos.mpr e), abs_neg, abs_of_nonneg h,
      abs_of_nonpos (e.trans (neg_nonpos.mpr h))]
    ring
  rw [max_eq_right e, sub_self, abs_zero, zero_add]

private theorem clip_clip {K L : ℝ} (h : K ≤ L) (x : ℝ) :
    clip K (clip L x) = clip K x := by
  unfold clip
  rw [min_max_distrib_left, ← min_assoc, min_eq_left h, ← max_assoc,
    max_eq_left ((min_le_right _ _).trans (neg_le_neg h))]

variable (P : Observation μ)

theorem norm_residual {K : ℝ} (h : 0 ≤ K) {x : L¹ₗ μ} (hx : P.condExp x = x) :
    ‖x - P.capped K x‖ + ‖P.capped K x‖ = ‖x‖ := by
  have e : P.table (P.quote x) = x := hx
  unfold capped
  conv_lhs => lhs; arg 1; lhs; rw [← e]
  conv_rhs => rw [← e]
  rw [← table_sub, norm_table, norm_table, norm_table, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [← add_mul, clip_abs_gap h]

theorem dist_capped {K L : ℝ} (hk : 0 ≤ K) (h : K ≤ L) (x : L¹ₗ μ) :
    dist (P.capped L x) (P.capped K x) + ‖P.capped K x‖ = ‖P.capped L x‖ := by
  have e := P.norm_residual hk (P.condExp_table (fun i => clip L (P.quote x i)))
  rw [dist_eq_norm]
  simpa only [capped, quote_table, clip_clip h] using e

end Observation

namespace ObservationFiltration
variable {F : ObservationFiltration μ} {s : ℕ → L¹ₗ μ}

theorem Martingale.norm_mono (hs : F.Martingale s) : Monotone (fun n => ‖s n‖) := by
  intro m n h
  simpa only [hs h] using (F.atTime m).norm_condExp_le (s n)

private theorem small_growth {a : ℕ → ℝ} (hm : Monotone a) {B : ℝ} (hb : ∀ n, a n ≤ B)
    {ε : ℝ} (he : 0 < ε) : ∀ᶠ n in atTop, ∀ m ≥ n, a m < a n + ε := by
  have bdd : BddAbove (Set.range a) := ⟨B, by rintro _ ⟨n, rfl⟩; exact hb n⟩
  filter_upwards [(tendsto_atTop_ciSup hm bdd).eventually
    (lt_mem_nhds (sub_lt_self _ he))] with n hn
  intro m _
  exact (le_ciSup bdd m).trans_lt (sub_lt_iff_lt_add.mp hn)

/-- First take the time limit, then remove the cap. -/
theorem Martingale.clipping_limits (hs : F.Martingale s) {B : ℝ} (hb : ∀ n, ‖s n‖ ≤ B) :
    ∃ (c : ℕ → L¹ₗ μ) (x : L¹ₗ μ),
      (∀ k : ℕ, Tendsto (fun n => (F.atTime n).capped k (s n)) atTop (𝓝 (c k))) ∧
      Tendsto c atTop (𝓝 x) ∧ ‖x‖ ≤ B ∧ F.condExp x = x := by
  choose c hc using fun k : ℕ => cauchySeq_tendsto_of_complete
    (hs.cauchy_capped ⟨B, hb⟩ (Nat.cast_nonneg (α := ℝ) k))
  have gap {k l : ℕ} (h : k ≤ l) :
      dist (c l) (c k) + ‖c k‖ = ‖c l‖ := by
    apply tendsto_nhds_unique (((hc l).dist (hc k)).add (hc k).norm)
    exact (hc l).norm.congr' (Eventually.of_forall fun n =>
      ((F.atTime n).dist_capped (Nat.cast_nonneg k) (Nat.cast_le.mpr h) (s n)).symm)
  have b (k : ℕ) : ‖c k‖ ≤ B := by
    apply le_of_tendsto (hc k).norm
    filter_upwards with n
    have eq := (F.atTime n).norm_residual (Nat.cast_nonneg k) (hs (le_refl n))
    exact (le_add_of_nonneg_left (norm_nonneg _)).trans (eq.le.trans (hb n))
  have mono : Monotone (fun k => ‖c k‖) :=
    fun _ _ h => (le_add_of_nonneg_left dist_nonneg).trans (gap h).le
  have cc : CauchySeq c := by
    apply Metric.cauchySeq_iff'.mpr
    intro ε he
    obtain ⟨k, hk⟩ := (small_growth mono b he).exists
    refine ⟨k, fun l hl => ?_⟩
    linarith [gap hl, hk l hl]
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete cc
  refine ⟨c, x, hc, hx, le_of_tendsto hx.norm (Eventually.of_forall b), ?_⟩
  have fixed {u : ℕ → L¹ₗ μ} {y : L¹ₗ μ} (t : Tendsto u atTop (𝓝 y))
      (e : ∀ n, F.condExp (u n) = u n) : F.condExp y = y :=
    tendsto_nhds_unique (F.condExp.continuous.continuousAt.tendsto.comp t)
      (t.congr' (Eventually.of_forall fun n => (e n).symm))
  apply fixed hx
  intro k
  apply fixed (hc k)
  intro n
  let y := (F.atTime n).capped k (s n)
  have hy : F.prices y n = y := (F.atTime n).condExp_table _
  simpa only [hy] using F.condExp_price y n

/-- A late clipped table approximates the limit. The *increase* in the
distance from that table over any later horizon is small as well. -/
theorem Martingale.exists_anchor (hs : F.Martingale s) {B : ℝ} (hb : ∀ n, ‖s n‖ ≤ B) :
    ∃ x : L¹ₗ μ, ‖x‖ ≤ B ∧ F.condExp x = x ∧
      ∀ R ε : ℝ, 0 < ε → ∃ (K : ℝ) (N : ℕ),
        R < K ∧ 0 ≤ K ∧ let a := (F.atTime N).capped K (s N)
        ‖a - x‖ < ε ∧ ∀ m ≥ N, ‖s m - a‖ < ‖s N - a‖ + ε := by
  obtain ⟨c, x, hc, hx, bx, fx⟩ := hs.clipping_limits hb
  refine ⟨x, bx, fx, fun R ε he => ?_⟩
  have hp : 0 < ε / 6 := by positivity
  obtain ⟨k, hk, hR⟩ := ((Metric.tendsto_nhds.mp hx _ hp).and
    (tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop R))).exists
  let u := fun n => (F.atTime n).capped k (s n)
  obtain ⟨N, hN⟩ := eventually_atTop.1 ((Metric.tendsto_nhds.mp (hc k) _ hp).and
    (small_growth hs.norm_mono hb hp))
  have hg := (hN N le_rfl).2
  refine ⟨k, N, hR, Nat.cast_nonneg _, ?_⟩
  have h (n : ℕ) (hn : N ≤ n) : dist (u n) (c k) < ε / 6 := (hN n hn).1
  change ‖u N - x‖ < ε ∧ ∀ m ≥ N, ‖s m - u N‖ < ‖s N - u N‖ + ε
  constructor
  · rw [← dist_eq_norm]
    linarith [dist_triangle (u N) (c k) x, h N le_rfl]
  intro m hm
  have gap (n : ℕ) : ‖s n - u n‖ + ‖u n‖ = ‖s n‖ :=
    (F.atTime n).norm_residual (Nat.cast_nonneg k) (hs (le_refl n))
  have du : ‖u m - u N‖ < ε / 3 := by
    rw [← dist_eq_norm]
    linarith [dist_triangle_right (u m) (u N) (c k), h m hm, h N le_rfl]
  have b := norm_sub_norm_le (u N) (u m)
  rw [norm_sub_rev] at b
  have g : ‖s m‖ < ‖s N‖ + ε / 6 := hg m hm
  have tr := dist_triangle (s m) (u m) (u N)
  simp only [dist_eq_norm] at tr
  linarith only [tr, gap m, gap N, b, du, g, he]

end ObservationFiltration
end
end LocaleLean.Integration
