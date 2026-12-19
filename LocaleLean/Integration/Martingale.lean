/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.ConditionalExpectation

/-! # Martingale convergence on finite observation filtrations

For a fixed cap K, the clipped price optimizes the quadratic score
2 a x - a² among |a| ≤ K. Its expected score increases along a
martingale and pays for the squared change of clipped prices. The score
is bounded by 2 K times the L¹ bound. Uniformly small clipping errors
then give L¹ convergence of the original prices.
-/

open scoped LocaleIntegral ENNReal Topology
namespace LocaleLean.Integration
open SigmaValuation SignedLayer Filter
noncomputable section
variable {X : Type*} [SigmaFrame X] {μ : SigmaValuation X} [IsFiniteValuation μ]

/-- Increasing information, with finitely many possible reports at each stage. -/
structure ObservationFiltration (μ : SigmaValuation X) where
  atTime : ℕ → Observation μ
  refine : ∀ {m n : ℕ}, m ≤ n → (atTime n).Refines (atTime m)

namespace Observation

def clip (K x : ℝ) := max (-K) (min K x)

theorem abs_clip {K : ℝ} (h : 0 ≤ K) (x : ℝ) : |clip K x| ≤ K := by
  unfold clip
  exact abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

theorem clip_eq {K x : ℝ} (h : |x| ≤ K) : clip K x = x := by
  rw [clip, min_eq_right (abs_le.mp h).2, max_eq_right (abs_le.mp h).1]

private theorem clip_sign {K x a : ℝ} (ha : |a| ≤ K) :
    0 ≤ (x - clip K x) * (clip K x - a) := by
  obtain ⟨lo, hi⟩ := abs_le.mp ha
  unfold clip
  rcases le_total K x with h | h
  · rw [min_eq_left h, max_eq_right (lo.trans hi)]
    exact mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hi)
  rw [min_eq_right h]
  rcases le_total x (-K) with e | e
  · rw [max_eq_left e]
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr e) (sub_nonpos.mpr lo)
  rw [max_eq_right e, sub_self, zero_mul]

variable (P : Observation μ)

def capped (K : ℝ) (s : L¹ₗ μ) : L¹ₗ μ := P.table (fun i => clip K (P.quote s i))

theorem norm_capped_le {K : ℝ} (h : 0 ≤ K) (s : L¹ₗ μ) :
    ‖P.capped K s‖ ≤ K * (μ ⊤).toReal := by
  rw [capped, norm_table, ← P.weight_sum, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_right (abs_clip h _) (P.weight_pos i).le

def score (s : L¹ₗ μ) (a : P.Index → ℝ) : ℝ :=
  ∑ i, (2 * a i * s.integralOn (P.cell i) - (a i)^2 * P.weight i)

def energy (K : ℝ) (s : L¹ₗ μ) : ℝ := P.score s (fun i => clip K (P.quote s i))

theorem energy_le {K : ℝ} (h : 0 ≤ K) (s : L¹ₗ μ) : P.energy K s ≤ 2 * K * ‖s‖ := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (P.sum_abs_le s) (by positivity : 0 ≤ 2 * K))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  refine (sub_le_self _ (mul_nonneg (sq_nonneg _) (P.weight_pos i).le)).trans ?_
  refine (le_abs_self _).trans ?_
  rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (abs_clip h _) (by norm_num))
    (abs_nonneg _)

theorem score_gap (s : L¹ₗ μ) {K : ℝ} (a : P.Index → ℝ) (ha : ∀ i, |a i| ≤ K) :
    ∑ i, (clip K (P.quote s i) - a i)^2 * P.weight i ≤ P.energy K s - P.score s a := by
  rw [energy, score, score, ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [← P.quote_mul s i]
  linarith only [mul_nonneg (clip_sign (x := P.quote s i) (ha i)) (P.weight_pos i).le]

theorem sq_dist_table (a b : P.Index → ℝ) :
    dist (P.table a) (P.table b) ^ 2 ≤
      (∑ i, (a i - b i)^2 * P.weight i) * (μ ⊤).toReal := by
  rw [dist_eq_norm, ← P.table_sub, norm_table, ← P.weight_sum]
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
  · exact fun i _ => mul_nonneg (sq_nonneg _) (P.weight_pos i).le
  · exact fun i _ => (P.weight_pos i).le
  · intro i _
    apply le_of_eq
    rw [mul_pow, sq_abs]
    ring

theorem integral_table (a : P.Index → ℝ) :
    (P.table a).integral = ∑ i, a i * P.weight i := by
  simp only [integral, integralOn_table, inf_top_eq, weight]

variable {P} {Q : Observation μ}

theorem Refines.transfer_score (h : P.Refines Q) (s : L¹ₗ μ) (a : Q.Index → ℝ) :
    P.score s (fun i => a (h.parent i)) = Q.score (Q.condExp s) a := by
  have weights := congrArg integral (h.table (fun j => (a j)^2))
  rw [integral_table, integral_table] at weights
  simp only [score, Finset.sum_sub_distrib, weights, on_cell]
  rw [h.transfer s (fun j => 2 * a j)]

end Observation

namespace ObservationFiltration
open Observation
variable (F : ObservationFiltration μ)

/-- Taking m = n includes adaptedness. -/
def Martingale (s : ℕ → L¹ₗ μ) : Prop :=
  ∀ ⦃m n : ℕ⦄, m ≤ n → (F.atTime m).condExp (s n) = s m

def prices (s : L¹ₗ μ) (n : ℕ) : L¹ₗ μ := (F.atTime n).condExp s

theorem martingale_prices (s : L¹ₗ μ) : F.Martingale (F.prices s) :=
  fun _ _ h => (F.refine h).coarse_fine s

/-- Uniform integrability in the equivalent clipping-error formulation
for adapted tables on a finite valuation. -/
def UniformlyIntegrable (s : ℕ → L¹ₗ μ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 0 ≤ K ∧ ∀ n, dist (s n) ((F.atTime n).capped K (s n)) < ε

variable {F} {s : ℕ → L¹ₗ μ}

theorem UniformlyIntegrable.bounded (h : F.UniformlyIntegrable s) :
    ∃ B : ℝ, ∀ n, ‖s n‖ ≤ B := by
  obtain ⟨K, hk, h⟩ := h 1 one_pos
  refine ⟨1 + K * (μ ⊤).toReal, fun n => ?_⟩
  have e := h n
  rw [dist_eq_norm] at e
  linarith [norm_sub_norm_le (s n) ((F.atTime n).capped K (s n)),
    (F.atTime n).norm_capped_le hk (s n)]

theorem Martingale.gap (hs : F.Martingale s) {m n : ℕ} (hm : m ≤ n) {K : ℝ} (hk : 0 ≤ K) :
    0 ≤ (F.atTime n).energy K (s n) - (F.atTime m).energy K (s m) ∧
    dist ((F.atTime n).capped K (s n)) ((F.atTime m).capped K (s m)) ^ 2 ≤
      ((F.atTime n).energy K (s n) - (F.atTime m).energy K (s m)) * (μ ⊤).toReal := by
  let a := fun j => clip K ((F.atTime m).quote (s m) j)
  let b := fun i => a ((F.refine hm).parent i)
  have e : (F.atTime n).score (s n) b = (F.atTime m).energy K (s m) := by
    unfold b
    rw [ (F.refine hm).transfer_score (s n) a, hs hm]
    rfl
  have bound := (F.atTime n).score_gap (s n) b (fun _ => abs_clip hk _)
  rw [e] at bound
  constructor
  · exact (Finset.sum_nonneg fun i _ =>
      mul_nonneg (sq_nonneg _) ((F.atTime n).weight_pos i).le).trans bound
  · have lift : (F.atTime m).capped K (s m) = (F.atTime n).table b :=
      ((F.refine hm).table a).symm
    rw [lift]
    exact ((F.atTime n).sq_dist_table _ b).trans
      (mul_le_mul_of_nonneg_right bound ENNReal.toReal_nonneg)

/-- Even just an L¹ bound gives convergence of every fixed clipping. -/
theorem Martingale.cauchy_capped (hs : F.Martingale s) (hb : ∃ B, ∀ n, ‖s n‖ ≤ B)
    {K : ℝ} (hk : 0 ≤ K) : CauchySeq (fun n => (F.atTime n).capped K (s n)) := by
  obtain ⟨B, hB⟩ := hb
  let E := fun n => (F.atTime n).energy K (s n)
  have mono : Monotone E := fun _ _ h => sub_nonneg.mp (hs.gap h hk).1
  have bdd : BddAbove (Set.range E) := by
    refine ⟨2 * K * B, ?_⟩
    rintro _ ⟨i, rfl⟩
    exact ((F.atTime i).energy_le hk (s i)).trans
      (mul_le_mul_of_nonneg_left (hB i) (by positivity))
  have t := ((tendsto_const_nhds (x := ⨆ i, E i)).sub
    (tendsto_atTop_ciSup mono bdd)).mul_const (μ ⊤).toReal
  rw [sub_self, zero_mul] at t
  apply Metric.cauchySeq_iff'.mpr
  intro ε hε
  obtain ⟨N, hN⟩ := (t.eventually (gt_mem_nhds (sq_pos_of_pos hε))).exists
  refine ⟨N, fun n hn => ?_⟩
  have h := (hs.gap hn hk).2.trans_lt
    (lt_of_le_of_lt (mul_le_mul_of_nonneg_right
      (sub_le_sub (le_ciSup bdd n) (le_refl (E N))) ENNReal.toReal_nonneg) hN)
  exact lt_of_not_ge fun e => h.not_ge (pow_le_pow_left₀ hε.le e 2)

theorem Martingale.converges (hs : F.Martingale s) (hu : F.UniformlyIntegrable s) :
    ∃ x : L¹ₗ μ, Tendsto s atTop (𝓝 x) ∧ F.prices x = s := by
  have hc : CauchySeq s := by
    apply Metric.cauchySeq_iff'.mpr
    intro ε hε
    obtain ⟨K, hk, h⟩ := hu (ε/3) (by positivity)
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff'.mp (hs.cauchy_capped hu.bounded hk)
      (ε/3) (by positivity)
    refine ⟨N, fun n hn => ?_⟩
    have tr := dist_triangle4 (s n) ((F.atTime n).capped K (s n))
      ((F.atTime N).capped K (s N)) (s N)
    rw [dist_comm ((F.atTime N).capped K (s N)) (s N)] at tr
    linarith [h n, h N, hN n hn]
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨x, hx, ?_⟩
  funext m
  exact tendsto_nhds_unique ((F.atTime m).condExp.continuous.continuousAt.tendsto.comp hx)
    (tendsto_const_nhds.congr' ((eventually_ge_atTop m).mono fun n hn => (hs hn).symm))

end ObservationFiltration
end
end LocaleLean.Integration
