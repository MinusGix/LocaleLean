/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.LevyUpward

/-! # A pointfree weak L¹ maximal inequality

Accumulate the cells with large absolute prices in order of observation.
Each cell is either already covered or disjoint from the earlier union.
Charge a new cell to the two accounts of a presentation, then take the
infimum over presentations. This controls all future revisions at once.
-/

open scoped LocaleIntegral ENNReal Topology
namespace LocaleLean.Integration
open SigmaValuation SignedLayer Filter SigmaCompleteLattice
noncomputable section
variable {X : Type*} [SigmaFrame X] {μ : SigmaValuation X} [IsFiniteValuation μ]

namespace Observation
variable (P : Observation μ)

def large (x : L¹ₗ μ) (t : ℝ) : X :=
  (Finset.univ.filter fun i => t < |P.quote x i|).sup P.cell

omit [IsFiniteValuation μ] in
theorem cell_le_large (x : L¹ₗ μ) (t : ℝ) (i : P.Index) (h : t < |P.quote x i|) :
    P.cell i ≤ P.large x t := Finset.le_sup (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)

omit [IsFiniteValuation μ] in
private theorem decides_sup (s : Finset P.Index) : P.Decides (s.sup P.cell) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact fun _ => Or.inr (by simp)
  | insert i s _ ih =>
    rw [Finset.sup_insert]
    exact (P.self_refines.decides i).sup ih

omit [IsFiniteValuation μ] in
theorem decides_large (x : L¹ₗ μ) (t : ℝ) : P.Decides (P.large x t) := P.decides_sup _

private theorem charge (p : IntegrablePair μ) (t : ℝ) (U : X) (hU : P.Decides U)
    (b : ENNReal.ofReal t * μ U ≤ ((p.pos + p.neg) •ₗ μ) U) :
    ENNReal.ofReal t * μ (P.large (SignedLayer.mk p) t ⊔ U) ≤
      ((p.pos + p.neg) •ₗ μ) (P.large (SignedLayer.mk p) t ⊔ U) := by
  classical
  let ρ := (p.pos + p.neg) •ₗ μ
  have cell (i : P.Index) (h : t < |P.quote (SignedLayer.mk p) i|) :
      ENNReal.ofReal t * μ (P.cell i) ≤ ρ (P.cell i) := by
    have hh := mul_le_mul_of_nonneg_right h.le (P.weight_pos i).le
    rw [← abs_of_pos (P.weight_pos i)] at hh
    rw [← abs_mul, abs_of_pos (P.weight_pos i), quote_mul, integralOn_mk] at hh
    rw [← ENNReal.ofReal_toReal (μ.measure_ne_top (P.cell i)), ← ENNReal.ofReal_mul'
      ENNReal.toReal_nonneg]
    refine (ENNReal.ofReal_le_ofReal hh).trans ?_
    unfold ρ
    rw [layerValuation_add]
    apply ENNReal.ofReal_le_of_le_toReal
    rw [ENNReal.toReal_add (p.pos_fin_on _) (p.neg_fin_on _), IntegrablePair.integralOn]
    exact (abs_sub _ _).trans (by simp)
  suffices ∀ s : Finset P.Index, (∀ i ∈ s, t < |P.quote (SignedLayer.mk p) i|) →
      ENNReal.ofReal t * μ (s.sup P.cell ⊔ U) ≤ ρ (s.sup P.cell ⊔ U) from
    this _ (fun _ hi => (Finset.mem_filter.mp hi).2)
  intro s
  induction s using Finset.induction_on with
  | empty => intro _; rw [Finset.sup_empty, bot_sup_eq]; exact b
  | insert i s _ ih =>
    intro h
    rw [Finset.sup_insert, sup_assoc]
    have tail := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    rcases ((P.decides_sup s).sup hU) i with e|e
    · rwa [sup_eq_right.mpr e]
    rw [μ.map_sup_of_Disjoint e, ρ.map_sup_of_Disjoint e, mul_add]
    exact add_le_add (cell i (h i (Finset.mem_insert_self _ _))) tail

end Observation

namespace ObservationFiltration
variable (F : ObservationFiltration μ)

def maximal (x : L¹ₗ μ) (t : ℝ) := σSup fun n => (F.atTime n).large x t

theorem maximal_le (x : L¹ₗ μ) (t : ℝ) :
    t * (μ (F.maximal x t)).toReal ≤ ‖x‖ := by
  rw [← ENNReal.ofReal_le_ofReal_iff (norm_nonneg _), ENNReal.ofReal_mul'
    ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (μ.measure_ne_top _), SignedLayer.ofReal_norm]
  refine le_iInf₂ fun p hp => ?_
  rw [← hp]
  let V := fun n => (F.atTime n).large (SignedLayer.mk p) t
  let ρ := (p.pos + p.neg) •ₗ μ
  have aux (n : ℕ) : (F.atTime n).Decides (partialSup V n) ∧
      ENNReal.ofReal t * μ (partialSup V n) ≤ ρ (partialSup V n) := by
    induction n with
    | zero => exact ⟨fun _ => Or.inr (by simp), by simp⟩
    | succ n ih =>
      rw [partialSup_succ]
      exact ⟨(((F.atTime n).decides_large _ _).sup ih.1).mono (F.refine (Nat.le_succ n)),
        (F.atTime n).charge p t _ ih.1 ih.2⟩
  change ENNReal.ofReal t * μ (σSup V) ≤ p.cost
  rw [σSup_eq_σSup_partialSup, μ.σcontinuous (partialSup_mono V), ENNReal.mul_iSup]
  apply iSup_le
  intro n
  refine (aux n).2.trans ((ρ.le_map_top _).trans ?_)
  rw [show ρ = (p.pos + p.neg) •ₗ μ from rfl, layerValuation_top, layerIntegral_add]
  exact le_rfl

/-- One exceptional open for every report from time N onwards.
Every cell with a price change larger than t lies entirely inside it. -/
theorem revision_bound (x : L¹ₗ μ) (t : ℝ) (N : ℕ) :
    ∃ U : X, t * (μ U).toReal ≤ dist (F.prices x N) x ∧
      ∀ n (h : N ≤ n) (i : (F.atTime n).Index),
        t < |(F.atTime n).quote x i - (F.atTime N).quote x ((F.refine h).parent i)| →
          (F.atTime n).cell i ≤ U := by
  refine ⟨F.maximal (x - F.prices x N) t, ?_, fun n h i hi => ?_⟩
  · rw [dist_comm, dist_eq_norm]
    exact F.maximal_le _ _
  apply le_trans _ (le_σSup (fun m => (F.atTime m).large (x - F.prices x N) t) n)
  apply Observation.cell_le_large
  rw [prices, Observation.condExp_apply]
  rw [← (F.refine h).quote_table ((F.atTime N).quote x) i] at hi
  unfold Observation.quote at *
  rw [← integralOnL_apply, map_sub, sub_div]
  exact hi

/-- A pointfree form of almost uniform stabilization. -/
theorem stabilizes (x : L¹ₗ μ) {t δ : ℝ} (ht : 0 < t) (hd : 0 < δ) :
    ∃ (N : ℕ) (U : X), (μ U).toReal < δ ∧
      ∀ n (h : N ≤ n) (i : (F.atTime n).Index),
        ¬ (F.atTime n).cell i ≤ U →
          |(F.atTime n).quote x i - (F.atTime N).quote x ((F.refine h).parent i)| ≤ t := by
  obtain ⟨N, hn⟩ := ((Metric.tendsto_nhds.mp (F.tendsto_condExp x)) (t * δ)
    (mul_pos ht hd)).exists
  obtain ⟨U, hu, h⟩ := F.revision_bound (F.condExp x) t N
  rw [prices_condExp] at hu
  refine ⟨N, U, lt_of_mul_lt_mul_left (hu.trans_lt hn) ht.le, fun n e i hi => ?_⟩
  have eq (m : ℕ) : (F.atTime m).quote (F.condExp x) = (F.atTime m).quote x := by
    rw [← Observation.quote_condExp, show (F.atTime m).condExp (F.condExp x) =
      (F.atTime m).condExp x from congrFun (F.prices_condExp x) m, Observation.quote_condExp]
  apply le_of_not_gt
  intro gt
  apply hi
  apply h n e i
  rwa [eq, eq]

/-- Combine countably many requirements with geometrically decreasing
budgets into one exceptional open. -/
theorem small_union {δ : ℝ} (hd : 0 < δ) (p : ℕ → X → Prop)
    (h : ∀ k, ∀ r : ℝ, 0 < r → ∃ V, (μ V).toReal < r ∧ p k V) :
    ∃ U, (μ U).toReal < δ ∧ ∀ k, ∃ V, V ≤ U ∧ p k V := by
  let r := fun k : ℕ => δ / 2 * (1 / 2 : ℝ)^k
  have hr (k : ℕ) : 0 < r k := by unfold r; positivity
  choose V small stable using fun k : ℕ => h k _ (hr (k + 1))
  refine ⟨σSup V, ?_, fun k => ⟨V k, le_σSup V k, stable k⟩⟩
  have bound (k : ℕ) : (μ (partialSup V k)).toReal + r k ≤ δ / 2 := by
    induction k with
    | zero => simp [r]
    | succ k ih =>
      rw [partialSup_succ]
      have sub := (ENNReal.toReal_mono
        (ENNReal.add_ne_top.mpr ⟨μ.measure_ne_top _, μ.measure_ne_top _⟩)
        (μ.map_sup (V k) (partialSup V k))).trans ENNReal.toReal_add_le
      have step : r (k + 1) = r k / 2 := by unfold r; rw [pow_succ]; ring
      linarith [small k]
  apply lt_of_le_of_lt _ (half_lt_self hd)
  rw [← ENNReal.ofReal_le_ofReal_iff (half_pos hd).le, ENNReal.ofReal_toReal
    (μ.measure_ne_top _), σSup_eq_σSup_partialSup, μ.σcontinuous (partialSup_mono V)]
  apply iSup_le
  intro k
  rw [← ENNReal.ofReal_toReal (μ.measure_ne_top (partialSup V k))]
  exact ENNReal.ofReal_le_ofReal (by linarith [bound k, hr k])

/-- A single open handles all accuracies, including arbitrarily fine ones. -/
theorem almost_uniform (x : L¹ₗ μ) {δ : ℝ} (hd : 0 < δ) :
    ∃ U : X, (μ U).toReal < δ ∧ ∀ t : ℝ, 0 < t → ∃ N : ℕ,
      ∀ n (h : N ≤ n) (i : (F.atTime n).Index),
        ¬ (F.atTime n).cell i ≤ U →
          |(F.atTime n).quote x i - (F.atTime N).quote x ((F.refine h).parent i)| < t := by
  obtain ⟨U, small, h⟩ := small_union (μ := μ) hd
    (fun (k : ℕ) V => ∃ N : ℕ, ∀ n (e : N ≤ n) (i : (F.atTime n).Index),
      ¬ (F.atTime n).cell i ≤ V →
        |(F.atTime n).quote x i - (F.atTime N).quote x ((F.refine e).parent i)| ≤
          1 / (k + 1 : ℝ)) (by
      intro k r hr
      obtain ⟨N, V, hv, he⟩ := F.stabilizes x
        (show (0 : ℝ) < 1 / (k + 1 : ℝ) by positivity) hr
      exact ⟨V, hv, N, he⟩)
  refine ⟨U, small, fun t ht => ?_⟩
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt ht
  obtain ⟨V, hv, N, stable⟩ := h k
  exact ⟨N, fun n e i hi => (stable n e i fun d => hi (d.trans hv)).trans_lt hk⟩

/-- All uniformly integrable martingales stabilize in this sense. -/
theorem Martingale.almost_uniform {F : ObservationFiltration μ} {s : ℕ → L¹ₗ μ}
    (hs : F.Martingale s) (hu : F.UniformlyIntegrable s) {δ : ℝ} (hd : 0 < δ) :
    ∃ U : X, (μ U).toReal < δ ∧ ∀ t : ℝ, 0 < t → ∃ N : ℕ,
      ∀ n (h : N ≤ n) (i : (F.atTime n).Index),
        ¬ (F.atTime n).cell i ≤ U →
          |(F.atTime n).quote (s n) i -
            (F.atTime N).quote (s N) ((F.refine h).parent i)| < t := by
  obtain ⟨x, rfl⟩ := hs.uniform_iff.mp hu
  simpa only [prices, Observation.quote_condExp] using F.almost_uniform x hd

end ObservationFiltration
end
end LocaleLean.Integration
