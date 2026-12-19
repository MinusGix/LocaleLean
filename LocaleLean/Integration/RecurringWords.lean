/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.ExactLaws
import LocaleLean.Integration.HighQuotes
import LocaleLean.Integration.NoAlarmConditioning

/-! # Every finite word occurs arbitrarily late on the random coin locale

A prefix can be extended by the prescribed word at a fixed positive
fraction of its cost. This rules out any positive sublocale avoiding the
word permanently. The search for the next occurrence is total and, for
a nonempty word, has no uniform finite deadline.
-/

open scoped LocaleIntegral ENNReal
namespace CantorSpace.Words
open LocaleLean.Integration SigmaCompleteLattice SigmaValuation SigmaSublocale NoAlarm
noncomputable section

variable {k : ℕ} (w : Fin k → Bool)

/-- The k bits starting at coordinate n equal w. -/
def occurs (n : ℕ) : Clopen RandomOpens :=
  (cylinder (Finset.Ico n (n + k)) (fun i => if h : i - n < k then w ⟨i - n, h⟩ else false)).map
    randomMap

theorem extend {n : ℕ} (v : Fin n → Bool) :
    (prefixObservation (n + k)).cell (Fin.append v w) ≤
      (prefixObservation n).cell v ⊓ (occurs w n).elt := by
  refine le_inf ?_ ?_
  · have h := random_prefix_le (Nat.le_add_right n k) (Fin.append v w)
    have e : (fun i : Fin n => Fin.append v w (Fin.castLE (Nat.le_add_right n k) i)) = v := by
      funext i
      exact Fin.append_left v w i
    rw [e] at h
    exact h
  apply randomMap.monotone
  intro x hx
  rw [mem_cylinder]
  intro i hi
  obtain ⟨a, b⟩ := Finset.mem_Ico.mp hi
  have lt : i - n < k := by omega
  rw [dite_eq_left lt]
  let j : Fin k := ⟨i - n, lt⟩
  have e := ((mem_prefix _ _).mp hx (Fin.natAdd n j)).trans (Fin.append_right v w j)
  change x (n + (i - n)) = w j at e
  rwa [Nat.add_sub_of_le a] at e

private theorem fraction {n : ℕ} (v : Fin n → Bool) :
    (randomValuation ((prefixObservation (n + k)).cell (Fin.append v w))).toReal =
      (2⁻¹ : ℝ) ^ k * (prefixObservation n).weight v := by
  unfold Observation.weight
  change (randomValuation (randomMap (prefixCylinder (Fin.append v w)).elt)).toReal =
    _ * (randomValuation (randomMap (prefixCylinder v).elt)).toReal
  rw [randomValuation_map, randomValuation_map, prefix_probability, prefix_probability,
    ENNReal.toReal_pow, ENNReal.toReal_pow, ENNReal.toReal_inv, pow_add, mul_comm]
  norm_num

/-- Every tail is covered by finite witnesses on Ran. -/
theorem cover (N : ℕ) : σSup (fun i => (occurs w (N + i)).elt) = ⊤ := by
  let U := σSup (fun i => (occurs w (N + i)).elt)
  by_contra bad
  have pos : randomValuation.outerSub (closedSub U) ≠ 0 :=
    fun h => bad ((Random.null_iff_no_closed _ random_fitted randomValuation_faithful _).mp h U
      le_rfl)
  let p := (2⁻¹ : ℝ) ^ k
  have pp : 0 < p := by unfold p; positivity
  obtain ⟨n, hn, v, gt⟩ := ObservationFiltration.subEvent_high coinReports_generate
    random_fitted pos N (sub_lt_self 1 pp)
  let C := (prefixObservation n).cell v
  have inside : (prefixObservation (n + k)).cell (Fin.append v w) ≤ C ⊓ U := by
    refine (extend w v).trans (inf_le_inf_left _ ?_)
    exact le_trans (by rw [Nat.add_sub_of_le hn]) (le_σSup
      (fun i => (occurs w (N + i)).elt) (n - N))
  have bound := ENNReal.toReal_mono (randomValuation.measure_ne_top _) (randomValuation.mono inside)
  rw [fraction w (n := n) v] at bound
  change 1 - p < (prefixObservation n).quote
    (SignedLayer.subEvent randomValuation random_fitted (closedSub U)) v at gt
  unfold Observation.quote at gt
  rw [lt_div_iff₀ ((prefixObservation n).weight_pos v), SignedLayer.integralOn_subEvent,
    inf_comm, subMass.difference randomValuation random_fitted] at gt
  change p * (randomValuation C).toReal ≤ _ at bound
  change (1 - p) * (randomValuation C).toReal <
    (randomValuation C).toReal - (randomValuation (C ⊓ U)).toReal at gt
  linarith only [gt, bound]

/-- The number of extra starts inspected until the first occurrence. -/
def waiting (N : ℕ) : Set ℕ →σ RandomOpens :=
  Search.firstAnswer (fun i => occurs w (N + i)) (cover w N)

theorem waiting_eq (N i : ℕ) : waiting w N {i} =
    (occurs w (N + i)).elt ⊓ (Search.seen (fun j => occurs w (N + j)) i).compl :=
  Search.firstAnswer_eq _ _ _

theorem waiting_decides (N : ℕ) (S : Set ℕ) : IsCompl (waiting w N S) (waiting w N Sᶜ) := by
  apply IsCompl.of_eq
  · rw [← SigmaFrameHom.map_inf, inf_compl_eq_bot, SigmaFrameHom.map_bot]
  · rw [← SigmaFrameHom.map_sup, sup_compl_eq_top, SigmaFrameHom.map_top]

/-- Any proposed finite bound misses a positive prefix, obtained by
repeating the bit opposite to the initial bit of w. -/
theorem no_deadline (hk : 0 < k) (N n : ℕ) :
    partialSup (fun i => (occurs w (N + i)).elt) n ≠ ⊤ := by
  let bit := w ⟨0, hk⟩
  let v : Fin (N + n) → Bool := fun _ => !bit
  let C := (prefixObservation (N + n)).cell v
  have d : Disjoint C (partialSup (fun i => (occurs w (N + i)).elt) n) := by
    apply Finset.disjoint_sup_right.mpr
    intro i hi
    have l := Finset.mem_range.mp hi
    apply disjoint_iff.mpr
    unfold C occurs
    change randomMap (prefixCylinder v).elt ⊓ randomMap _ = ⊥
    rw [← randomMap.map_inf, ← randomMap.map_bot]
    apply congrArg randomMap
    apply eq_bot_iff.mpr
    intro x hx
    have a : x (N + i) = !bit := (mem_prefix _ _).mp hx.1 ⟨N + i, by omega⟩
    have b : x (N + i) = bit := by
      have e := (mem_cylinder _ _ _).mp hx.2 (N + i) (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩)
      simpa [bit, hk] using e
    have fail : (!bit) = bit := a.symm.trans b
    exact False.elim ((by decide : ∀ a : Bool, (!a) ≠ a) bit fail)
  intro e
  rw [e, disjoint_iff, inf_top_eq] at d
  exact (prefixObservation (N + n)).positive v
    ((congrArg randomValuation d).trans randomValuation.map_bot)

end
end CantorSpace.Words
