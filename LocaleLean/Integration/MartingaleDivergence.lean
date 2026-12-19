/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.AlmostSure
import LocaleLean.Measure.OuterMeasure

/-! # The sublocale of persistent oscillations

A swing is witnessed by two finite reports. A fixed size of swing
occurring arbitrarily late gives a countable meet of open sublocales.
Taking their join over all reciprocal thresholds describes divergence
without referring to a limit or a sample path.
-/

open scoped LocaleIntegral ENNReal
namespace LocaleLean.Integration.ObservationFiltration
open SigmaValuation SigmaCompleteLattice
open SigmaSublocale (openSub openSub_mono)
noncomputable section
variable {X : Type*} [SigmaFrame X] {μ : SigmaValuation X} [IsFiniteValuation μ]
  (F : ObservationFiltration μ)

def swings (s : ℕ → L¹ₗ μ) (t : ℝ) (N : ℕ) : X :=
  σSup fun i => σSup fun j =>
    (F.atTime (N+i+j)).large (s (N+i+j) - s (N+i)) t

def divergence (s : ℕ → L¹ₗ μ) : SigmaSublocale X :=
  SigmaSublocale.iSup fun k => SigmaSublocale.iInf fun N =>
    openSub (F.swings s (1 / (k + 1 : ℝ)) N)

variable {F} {s : ℕ → L¹ₗ μ} {x : L¹ₗ μ}

omit [IsFiniteValuation μ] in
theorem AlmostUniformly.swings_small (h : F.AlmostUniformly s x) {δ : ℝ} (hd : 0 < δ) :
    ∃ U : X, (μ U).toReal < δ ∧ ∀ t : ℝ, 0 < t → ∃ N, F.swings s t N ≤ U := by
  obtain ⟨U, hu, stable⟩ := h δ hd
  refine ⟨U, hu, fun t ht => ?_⟩
  obtain ⟨N, hn⟩ := stable _ (half_pos ht)
  refine ⟨N, ?_⟩
  apply σSup_le
  intro i
  apply σSup_le
  intro j
  apply Finset.sup_le
  intro a ha
  by_contra e
  let n := N + i
  let m := N + i + j
  let P := F.atTime m
  have gt : t < |P.quote (s m - s n) a| := (Finset.mem_filter.mp ha).2
  have eq : P.quote (s m - s n) a = P.quote (s m) a - P.quote (s n) a := by
    unfold Observation.quote
    rw [← SignedLayer.integralOnL_apply, map_sub, sub_div]
    rfl
  rw [eq] at gt
  have b := hn n (Nat.le_add_right _ _) m (Nat.le_add_right _ _) a e
  have c := hn m (by unfold m; omega) m le_rfl a e
  rw [abs_sub_comm] at b
  exact gt.not_ge ((abs_sub_le _ _ _).trans ((add_lt_add c b).le.trans (add_halves t).le))

/-- The entire divergence sublocale has outer measure zero. -/
theorem AlmostUniformly.outerSub_divergence (h : F.AlmostUniformly s x) :
    μ.outerSub (F.divergence s) = 0 := by
  by_contra he
  have pos := ENNReal.toReal_pos he (ne_top_of_le_ne_top (μ.measure_ne_top ⊤)
    (μ.outerSub_le_top _))
  obtain ⟨U, hu, a⟩ := h.swings_small pos
  have le : F.divergence s ≤ openSub U := by
    apply SigmaSublocale.iSup_le
    intro k
    obtain ⟨N, hn⟩ := a (1 / (k + 1 : ℝ)) (by positivity)
    exact (SigmaSublocale.iInf_le _ N).trans (openSub_mono hn)
  exact hu.not_ge (ENNReal.toReal_mono (μ.measure_ne_top _) (μ.outerSub_le_of_le le))

theorem Martingale.outerSub_divergence (hs : F.Martingale s) {B : ℝ} (hb : ∀ n, ‖s n‖ ≤ B) :
    μ.outerSub (F.divergence s) = 0 := by
  obtain ⟨_, _, _, h⟩ := hs.almost_sure hb
  exact h.outerSub_divergence

/-- The original stabilization statement with the L¹ bound in place
of uniform integrability. -/
theorem Martingale.almost_uniform_of_bounded (hs : F.Martingale s) {B : ℝ}
    (hb : ∀ n, ‖s n‖ ≤ B) {δ : ℝ} (hd : 0 < δ) :
    ∃ U : X, (μ U).toReal < δ ∧ ∀ t : ℝ, 0 < t → ∃ N : ℕ,
      ∀ n (h : N ≤ n) (i : (F.atTime n).Index),
        ¬ (F.atTime n).cell i ≤ U →
          |(F.atTime n).quote (s n) i -
            (F.atTime N).quote (s N) ((F.refine h).parent i)| < t := by
  obtain ⟨x, _, _, h⟩ := hs.almost_sure hb
  obtain ⟨U, hu, stable⟩ := h δ hd
  refine ⟨U, hu, fun t ht => ?_⟩
  obtain ⟨N, hn⟩ := stable _ (half_pos ht)
  refine ⟨N, fun n e i hi => ?_⟩
  have b := hn N le_rfl n e i hi
  rw [hs.quote_parent e, abs_sub_comm] at b
  exact (abs_sub_le _ _ _).trans_lt ((add_lt_add (hn n e n le_rfl i hi) b).trans_eq (add_halves t))

end
end LocaleLean.Integration.ObservationFiltration
