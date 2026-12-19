/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/

import LocaleLean.Integration.ExactConvergence
import LocaleLean.Integration.SignedTransport
import LocaleLean.Integration.RayBounds

/-! # Local uniform convergence to the actual continuous version

Once the later-cell estimates hold on a patch, they bound the limiting
real on every current cell meeting that patch. The proof takes integrals
over refined subreports and passes to the limit using the price tables
of the limiting class. The original martingale may fail to converge in L¹.
-/

open scoped LocaleIntegral ENNReal Topology
namespace LocaleLean.Integration.ObservationFiltration
open SigmaValuation Conditioning Reals Filter SignedLayer
open SigmaSublocale (IsFitted)
noncomputable section
universe u
variable {X Y : Type u} [SigmaFrame X] [SigmaFrame Y]
  {μ : SigmaValuation X} [IsFiniteValuation μ] {ν : SigmaValuation Y} [IsFiniteValuation ν]
  {G : ObservationFiltration μ} {s : ℕ → L¹ₗ μ} {x : L¹ₗ μ} {b : X →σ Y} {V : Y}

private theorem table_bound (fit : IsFitted X) (faith : Random.IsFaithful ν)
    (hm : ∀ U, ν (b U) = μ U) (P : Observation μ) (a : P.Index → ℝ) {l r : ℝ}
    (ok : ∀ i, b (P.cell i) ⊓ V ≠ ⊥ → a i ∈ Set.Icc l r) :
    (transport fit faith b hm (P.table a)).integralOn V ∈
      Set.Icc (l * (ν V).toReal) (r * (ν V).toReal) := by
  let w (i) := (ν (b (P.cell i) ⊓ V)).toReal
  have total : (∑ i, w i) = (ν V).toReal := by
    unfold w
    rw [← ENNReal.toReal_sum (fun i _ => ν.measure_ne_top _)]
    apply congrArg ENNReal.toReal
    simpa only [map_apply, restrict_apply, inf_comm V, b.map_top, top_inf_eq] using
      P.sum_mass ((ν.restrict V).map b)
  have good (i) : l * w i ≤ a i * w i ∧ a i * w i ≤ r * w i := by
    by_cases h : b (P.cell i) ⊓ V = ⊥
    · simp [w, h]
    exact ⟨mul_le_mul_of_nonneg_right (ok i h).1 ENNReal.toReal_nonneg,
      mul_le_mul_of_nonneg_right (ok i h).2 ENNReal.toReal_nonneg⟩
  rw [transport_table, ← total, Finset.mul_sum, Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun i _ => (good i).1, Finset.sum_le_sum fun i _ => (good i).2⟩

/-- If every sufficiently late cell meeting a patch quotes within a
fixed interval, the integral on every smaller patch obeys the same bounds. -/
theorem local_integrals (fit : IsFitted X) (faith : Random.IsFaithful ν)
    (hm : ∀ U, ν (b U) = μ U) (fix : G.condExp x = x)
    {l r : ℝ} (ok : ∀ᶠ m in atTop, ∀ j, b ((G.atTime m).cell j) ⊓ V ≠ ⊥ →
      (G.atTime m).quote x j ∈ Set.Icc l r) :
    ∀ W ≤ V, l * (ν W).toReal ≤ (transport fit faith b hm x).integralOn W ∧
      (transport fit faith b hm x).integralOn W ≤ r * (ν W).toReal := by
  intro W le
  have lim := G.tendsto_condExp x
  rw [fix] at lim
  have a := ((integralOnL ν W).continuous.comp
    (transport fit faith b hm).continuous).continuousAt.tendsto.comp lim
  apply isClosed_Icc.mem_of_tendsto a
  filter_upwards [ok] with m bound
  change (transport fit faith b hm ((G.atTime m).condExp x)).integralOn W ∈ _
  rw [Observation.condExp_apply]
  exact table_bound fit faith hm _ _ fun j ne => bound j
    (fun e => ne (bot_unique ((inf_le_inf_left _ le).trans e.le)))

/-- At a given tolerance, every late cell has a rational interval
containing the limiting real within tolerance of the original quote. -/
def Within (G : ObservationFiltration μ) (s : ℕ → L¹ₗ μ) (F : C Y) (b : X →σ Y)
    (V : Y) (t : ℝ) : Prop := ∃ N : ℕ, ∀ n ≥ N, ∀ i, ∃ p q : ℚ,
      (G.atTime n).quote (s n) i - t < (p : ℝ) ∧
      (q : ℝ) < (G.atTime n).quote (s n) i + t ∧
      b ((G.atTime n).cell i) ⊓ V ≤ F (gen p q)

/-- Uniform convergence on the same patch for all tolerances. -/
def RealOn (G : ObservationFiltration μ) (s : ℕ → L¹ₗ μ) (F : C Y) (b : X →σ Y) (V : Y) :
    Prop := ∀ t : ℝ, 0 < t → G.Within s F b V t

theorem StableOn.real (fit : IsFitted X) (faith : Random.IsFaithful ν)
    {hm : ∀ U, ν (b U) = μ U} (mart : G.Martingale s) (fix : G.condExp x = x)
    {F : C Y} (ver : Version b hm x F) (h : G.StableOn s x b V) :
    G.RealOn s F b V := by
  intro t pos
  obtain ⟨N, hn⟩ := h (t/2) (by positivity)
  refine ⟨N, fun n en i => ?_⟩
  let P := G.atTime n
  let v := P.quote (s n) i
  obtain ⟨p, pl, ph⟩ := exists_rat_btwn (show v - t < v - t/2 by linarith)
  obtain ⟨q, ql, qh⟩ := exists_rat_btwn (show v + t/2 < v + t by linarith)
  refine ⟨p, q, pl, qh, (ver.transport_represents fit faith).interval_of_averages
    faith ph ql (local_integrals fit faith hm fix ?_)⟩
  filter_upwards [eventually_ge_atTop n] with m em
  intro j hit
  let Q := G.atTime m
  have sub : Q.cell j ≤ P.cell i := by
    rcases (G.refine em).decides i j with le | dis
    · exact le
    apply False.elim
    apply hit
    rw [← inf_assoc, ← b.map_inf, dis.eq_bot, b.map_bot, bot_inf_eq]
  have smaller : b (Q.cell j) ⊓ V ≠ ⊥ := fun e =>
    hit (bot_unique ((inf_le_inf_left _ inf_le_right).trans e.le))
  have price : Q.quote (s n) j = v := by
    have table : P.table (P.quote (s n)) = s n := mart le_rfl
    have c := P.table_on (P.quote (s n)) i sub
    rw [table] at c
    rw [Observation.quote, c]
    exact mul_div_cancel_right₀ _ (Q.weight_pos j).ne'
  have gap := hn n en m em j smaller
  change |Q.quote (s n) j - Q.quote x j| < _ at gap
  rw [price, abs_lt] at gap
  change v - t/2 ≤ Q.quote x j ∧ Q.quote x j ≤ v + t/2
  constructor <;> linarith only [gap]

end
end LocaleLean.Integration.ObservationFiltration
