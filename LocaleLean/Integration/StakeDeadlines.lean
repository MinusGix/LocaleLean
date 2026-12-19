/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/

import LocaleLean.Integration.ReversingStake
import LocaleLean.Integration.CauchyCriterion
import LocaleLean.Integration.RecurringWords

/-! # Convergence at every accuracy with no common patch

For each fixed accuracy, a run of heads guarantees a local deadline on
the original random coin locale. On every nonempty open a sufficiently
small scale of changes can still occur arbitrarily late. The divergence
sublocale is empty and the limit is continuous without any refinement.
-/

open scoped LocaleIntegral ENNReal Topology
namespace CantorSpace.Stake
open LocaleLean.Integration ObservationFiltration SigmaValuation Filter
open NoAlarm (child quote_children)
noncomputable section

open SigmaCompleteLattice

def word (x : ℕ → Bool) (n : ℕ) : Fin n → Bool := fun i => x i

def cell (x : ℕ → Bool) (n : ℕ) := (prefixObservation n).cell (word x n)

theorem cell_anti (x : ℕ → Bool) : Antitone (cell x) :=
  fun _ _ le => random_prefix_le le _

/-- The prices on a later cell give exactly the recorded values. The
ordinary stream is used only to describe a finite word. -/
theorem quoted (x : ℕ → Bool) {n m : ℕ} (le : n ≤ m) :
    (prefixObservation m).quote (account n) (word x m) = value x n := by
  have h : ∀ i < n, pad (word x n) i = x i :=
    fun i hi => pad_eq _ ⟨i, hi⟩
  have sub : (prefixObservation m).cell (word x m) ≤ (prefixObservation n).cell (word x n) :=
    cell_anti x le
  unfold Observation.quote account
  rw [(prefixObservation n).table_on (prices n) (word x n) sub]
  exact (mul_div_cancel_right₀ _ ((prefixObservation m).weight_pos (word x m)).ne').trans
    (depends h).1

theorem run (x : ℕ → Bool) (n k : ℕ) (heads : ∀ i < k, x (n + i) = true) :
    |stake x (n + k)| ≤ (2⁻¹ : ℝ) ^ k := by
  induction k with
  | zero => simpa [stake] using stake_le x (Nat.zero_le n)
  | succ k ih =>
    have eq := heads k (Nat.lt_succ_self k)
    rw [Nat.add_succ, stake, ite_eq_left eq, abs_div, pow_succ, ← div_eq_mul_inv]
    simpa using div_le_div_of_nonneg_right (ih fun i hi => heads i (by omega))
      (by norm_num : (0 : ℝ) ≤ 2)

def heads (k n : ℕ) := (Words.occurs (fun _ : Fin k => true) n).elt

private theorem realize {k n m : ℕ} {w : Fin m → Bool}
    (hit : (prefixObservation m).cell w ⊓ heads k n ≠ ⊥) :
    ∃ x : ℕ → Bool, word x m = w ∧ ∀ i < k, x (n + i) = true := by
  let B := cylinder (Finset.Ico n (n + k))
    (fun i => if _ : i - n < k then true else false)
  have ex : ∃ x, x ∈ (prefixCylinder w).elt ⊓ B.elt := by
    by_contra! bad
    apply hit
    have z : (prefixCylinder w).elt ⊓ B.elt = ⊥ :=
      bot_unique fun x h => (bad x h).elim
    change randomMap (prefixCylinder w).elt ⊓ randomMap B.elt = ⊥
    rw [← randomMap.map_inf, z, randomMap.map_bot]
  obtain ⟨x, hx, hb⟩ := ex
  refine ⟨x, funext ((mem_prefix _ x).mp hx), fun i hi => ?_⟩
  have e := (mem_cylinder _ _ x).mp hb (n + i) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
  simpa [hi] using e

/-- Every patch witnessing k consecutive heads has a concrete deadline. -/
theorem after_heads {k : ℕ} {t : ℝ} (small : 3 * (2⁻¹ : ℝ) ^ k ≤ t) (n : ℕ) :
    coinReports.swings account t (n + k) ⊓ heads k n = ⊥ := by
  apply (swings_off_iff (b := SigmaFrameHom.id) (F := coinReports)
    (s := account) (t := t) (V := heads k n) (N := n+k)).mpr
  intro i hi m hm w hit
  obtain ⟨x, rfl, all⟩ := realize (w := w) hit
  change |(prefixObservation m).quote (account m) (word x m) -
    (prefixObservation m).quote (account i) (word x m)| ≤ t
  rw [quoted x le_rfl, quoted x hm]
  exact (future x hm).trans ((mul_le_mul_of_nonneg_left
    ((stake_le x hi).trans (run x n k all)) (by norm_num : (0 : ℝ) ≤ 3)).trans small)

theorem local_cauchy : coinReports.LocallyCauchy account SigmaFrameHom.id := by
  intro j
  have h : Tendsto (fun k : ℕ => 3 * (2⁻¹ : ℝ) ^ k) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num)).const_mul 3
  obtain ⟨k, hk⟩ := (h.eventually (gt_mem_nhds
    (show (0 : ℝ) < 1 / (j+1 : ℝ) by positivity))).exists
  have cov := Words.cover (fun _ : Fin k => true) 0
  simp only [Nat.zero_add] at cov
  exact ⟨heads k, cov, fun n => ⟨n + k, after_heads hk.le n⟩⟩

theorem empty_divergence : coinReports.divergence account = ⊥ :=
  local_cauchy.divergence_eq_bot

private theorem tails {n : ℕ} (w : Fin n → Bool) {m : ℕ} (le : n ≤ m) :
    |stake (pad w) m| = |stake (pad w) n| := by
  induction m, le using Nat.le_induction with
  | base => rfl
  | succ m h ih =>
    have e : pad w m = false := dite_eq_right h.not_gt
    rw [stake, e]
    simpa using ih

/-- Every initial report leaves some price change possible arbitrarily
late. The size is fixed once the report is chosen. -/
theorem late_change (U : RandomOpens) (ne : U ≠ ⊥) :
    ∃ k : ℕ, ∀ N, coinReports.swings account (1 / (k+1 : ℝ)) N ⊓ U ≠ ⊥ := by
  obtain ⟨D, eq, basic⟩ := random_prefix_cover U
  obtain ⟨j, hj⟩ : ∃ j, (D j).elt ≠ ⊥ := by
    by_contra! all
    exact ne (eq.symm.trans (bot_unique (σSup_le _ _ fun j => (all j).le)))
  rcases basic j with h | ⟨n, w, e⟩
  · exact (hj (by rw [h]; rfl)).elim
  let x := pad w
  have sub : cell x n ≤ U := by
    have h : word x n = w := funext (pad_eq w)
    rw [cell, h, ← eq]
    exact le_trans (by rw [e]; exact le_rfl) (le_σSup (fun i => (D i).elt) j)
  obtain ⟨k, lt⟩ := exists_nat_one_div_lt (stake_pos x n)
  refine ⟨k, fun N bad => ?_⟩
  let m := max N n
  have hit : cell x (m+1) ⊓ U ≠ ⊥ := by
    rw [inf_eq_left.mpr ((cell_anti x (show n ≤ m+1 by unfold m; omega)).trans sub)]
    exact fun z => (prefixObservation (m+1)).positive (word x (m+1))
      ((congrArg randomValuation z).trans randomValuation.map_bot)
  have bound := (swings_off_iff (F := coinReports) (s := account) (b := SigmaFrameHom.id)
    (V := U) (t := 1 / (k+1 : ℝ)) (N := N)).mp bad
      m (le_max_left _ _) (m+1) (Nat.le_succ m) (word x (m+1)) hit
  change |(prefixObservation (m+1)).quote (account (m+1)) (word x (m+1)) -
    (prefixObservation (m+1)).quote (account m) (word x (m+1))| ≤ _ at bound
  rw [quoted x le_rfl, quoted x (Nat.le_succ m), change_size] at bound
  exact lt.not_ge ((tails w (show n ≤ m from le_max_right _ _)).ge.trans bound)

theorem no_uniform_patch (F : Reals.C RandomOpens) (U : RandomOpens) (ne : U ≠ ⊥) :
    ¬ coinReports.RealOn account F SigmaFrameHom.id U := by
  intro h
  obtain ⟨k, late⟩ := late_change U ne
  obtain ⟨N, no⟩ := h.cauchy fair k
  exact late N no

/-- The same limiting class is obtained in mean and locally, with no
new reports added. The patches necessarily depend on the accuracy. -/
theorem continuous_limit :
    ∃ (x : L¹ₗ randomValuation) (F : Reals.C RandomOpens),
      Tendsto account atTop (𝓝 x) ∧ x.Represents F ∧
      coinReports.LocallyConverges account F SigmaFrameHom.id ∧
      ∀ U, U ≠ ⊥ → ¬ coinReports.RealOn account F SigmaFrameHom.id U := by
  obtain ⟨x, lim, eq⟩ := converges
  have fix : coinReports.condExp x = x :=
    tendsto_nhds_unique (coinReports.tendsto_condExp x) (tendsto_coinPrices x)
  have au : coinReports.AlmostUniformly account x := eq ▸ coinReports.prices_almostUniformly x
  obtain ⟨F, ver, ok, _⟩ := local_cauchy.version NoAlarm.random_fitted NoAlarm.random_fitted
    randomValuation_faithful (fun _ => rfl) fair fix au
  refine ⟨x, F, lim, ?_, ok, no_uniform_patch F⟩
  obtain ⟨p, rfl, rep⟩ := ver
  exact rep

end
end CantorSpace.Stake
