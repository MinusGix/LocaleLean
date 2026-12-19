/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/

import LocaleLean.Integration.DiscreteCost
import LocaleLean.Integration.FiniteDecisions
import LocaleLean.Integration.TailLaws

/-! # A natural number of arbitrarily small mean can certify local deadlines

Decide a nested sequence of old alarms. The index of the first silent
alarm is a total natural-valued report. Its mean can be made arbitrarily
small. The index is a label for a patch, with no bound on the time
needed to recognize it or on the convergence deadline on that patch.
-/

open scoped LocaleIntegral ENNReal
open SigmaCompleteLattice SigmaValuation
open SigmaSublocale (IsFitted openSub pullback)
namespace LocaleLean.Integration
noncomputable section
variable {X : Type*} [SigmaFrame X] {μ : SigmaValuation X} [IsFiniteValuation μ]
  (fit : IsFitted X)

namespace Conditioning

/-- Speed up a decreasing system of good exceptional opens until the
sum of all their costs meets the requested budget. -/
theorem summable_exceptions {P : X → Prop}
    (meet : ∀ A B, P A → P B → P (A ⊓ B))
    (small : ∀ ε : ℝ, 0 < ε → ∃ U, (μ U).toReal < ε ∧ P U)
    {ε : ℝ} (he : 0 < ε) :
    ∃ E : ℕ → X, Antitone E ∧ (∑' n, μ (E n)) < ENNReal.ofReal ε ∧
      ∀ n, (μ (E n)).toReal < 1 / (n + 1 : ℝ) ∧ P (E n) := by
  obtain ⟨U, anti, good⟩ := decreasing_exceptions μ meet small
  let r : ℝ≥0∞ := 2⁻¹
  let w (n : ℕ) := ENNReal.ofReal (ε/2) * r ^ (n+1)
  have pos (n) : 0 < (w n).toReal := by
    unfold w r
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_pow,
      ENNReal.toReal_inv]
    simp only [ENNReal.toReal_ofNat]
    positivity
  choose k hk using fun n => exists_nat_one_div_lt (pos n)
  let j (n) := (Finset.range (n+1)).sup k
  have mo : Monotone j := fun _ _ h =>
    Finset.sup_mono (Finset.range_mono (Nat.succ_le_succ h))
  have sub (n) : μ (U (j n)) ≤ w n := by
    have le : k n ≤ j n := Finset.le_sup (f := k) (Finset.mem_range.mpr (Nat.lt_succ_self n))
    apply le_trans (μ.mono (anti le))
    apply le_trans _ (ENNReal.ofReal_toReal_le)
    exact ((ENNReal.lt_ofReal_iff_toReal_lt (μ.measure_ne_top _)).mpr
      ((good _).1.trans (hk n))).le
  refine ⟨fun n => U (max n (j n)), anti.comp_monotone (monotone_id.max mo), ?_, fun n =>
    ⟨(ENNReal.toReal_mono (μ.measure_ne_top _) (μ.mono (anti (le_max_left n (j n))))).trans_lt
      (good _).1, (good _).2⟩⟩
  have total : ∑' n, r ^ (n+1) = 1 := by
    simp_rw [r, pow_succ]
    rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric_two, ENNReal.mul_inv_cancel] <;> norm_num
  calc
    _ ≤ ∑' n, w n := tsum_le_tsum fun n =>
      (μ.mono (anti (le_max_right n (j n)))).trans (sub n)
    _ = ENNReal.ofReal (ε/2) := by unfold w; rw [ENNReal.tsum_mul_left, total, mul_one]
    _ < _ := (ENNReal.ofReal_lt_ofReal_iff he).mpr (half_lt_self he)

abbrev decisions (μ : SigmaValuation X) [IsFiniteValuation μ] (E : ℕ → X) := requests μ E Set.univ

/-- Enough information for the whole family is encoded by the first
silent alarm. Every question about that index has a clopen answer. -/
theorem cheap_index {P : X → Prop}
    (meet : ∀ A B, P A → P B → P (A ⊓ B))
    (small : ∀ ε : ℝ, 0 < ε → ∃ U, (μ U).toReal < ε ∧ P U)
    {ε : ℝ} (he : 0 < ε) :
    ∃ (E : ℕ → X) (a : Set ℕ →σ Space fit (decisions μ E)),
      Antitone E ∧ Search.mean (law fit (decisions μ E)) a < ENNReal.ofReal ε ∧
      σSup (fun i => a (Set.Iic i)) = ⊤ ∧
      ∀ i, P (E i) ∧ a (Set.Ioi i) = base fit (decisions μ E) (E i) ∧
        IsCompl (base fit (decisions μ E) (E i)) (a (Set.Iic i)) := by
  obtain ⟨E, anti, total, good⟩ := summable_exceptions meet small he
  let s := decisions μ E
  let b := base fit s
  obtain ⟨W, cov, c⟩ := cover_complements (law_faithful fit s) b (law_base fit s)
    (U := E) (fun i => (good i).1) (fun i => request_decided μ fit (E := E) (Set.mem_univ i))
  let C := fun i => (⟨W i, b (E i), (c i).symm⟩ : Clopen (Space fit s))
  have mono : Monotone fun i => (C i).elt :=
    fun i j h => (c j).Antitone (c i) (b.monotone (anti h))
  let a := Search.firstAnswer C cov
  have by_i (i) : a (Set.Iic i) = W i := Search.firstAnswer_by C cov mono i
  have tail (i) : a (Set.Ioi i) = b (E i) := Search.firstAnswer_tail C cov mono i
  refine ⟨E, a, anti, ?_, by rw [funext by_i, cov],
    fun i => ⟨(good i).2, tail i, by rw [by_i]; exact c i⟩⟩
  rw [Search.mean_eq_sum_tails]
  exact lt_of_eq_of_lt (tsum_congr fun i => by rw [tail]; exact law_base fit s _) total

theorem cheap_removal (faith : Random.IsFaithful μ) {Z : SigmaSublocale X} (hz : μ.outerSub Z = 0)
    (ne : Z ≠ ⊥) {ε : ℝ} (he : 0 < ε) :
    ∃ (E : ℕ → X) (a : Set ℕ →σ Space fit (decisions μ E)),
      Antitone E ∧ Search.mean (law fit (decisions μ E)) a < ENNReal.ofReal ε ∧
      pullback (base fit (decisions μ E)) Z = ⊥ ∧
      ∀ n, Z ≤ openSub (E n) ∧ a (Set.Ioi n) = base fit (decisions μ E) (E n) ∧
        0 < law fit (decisions μ E) (a (Set.Ioi n)) := by
  have meet (A B) (h : Z ≤ openSub A) (g : Z ≤ openSub B) : Z ≤ openSub (A ⊓ B) := by
    rw [SigmaSublocale.openSub_inf]
    exact le_inf h g
  obtain ⟨E, a, anti, cost, cov, info⟩ := cheap_index fit meet (null_neighborhood hz) he
  refine ⟨E, a, anti, cost, pullback_eq_bot_of_cover _ (U := E) cov (fun i => (info i).1)
    (fun i => (info i).2.2.inf_eq_bot), fun n => ⟨(info n).1, (info n).2.1, ?_⟩⟩
  rw [(info n).2.1, law_base]
  apply pos_iff_ne_zero.mpr
  intro e
  have sub := (info n).1
  apply ne
  exact bot_unique (sub.trans (by
    rw [show E n = ⊥ from ?_, SigmaSublocale.openSub_bot]
    exact (faith _ _ bot_le (μ.map_bot.trans e.symm)).symm))

end Conditioning

namespace TailLaw
open Conditioning

/-- The index simultaneously supplies a deadline for every requirement. -/
theorem cheap_deadlines {A : ℕ → ℕ → X} (ha : ∀ k, Antitone (A k))
    (hz : μ.outerSub (exception A) = 0) {ε : ℝ} (he : 0 < ε) :
    ∃ (E : ℕ → X) (a : Set ℕ →σ Space fit (decisions μ E)),
      Search.mean (law fit (decisions μ E)) a < ENNReal.ofReal ε ∧
      σSup (fun i => a (Set.Iic i)) = ⊤ ∧
      pullback (base fit (decisions μ E)) (exception A) = ⊥ ∧
      ∀ i, On A (base fit (decisions μ E)) (a (Set.Iic i)) := by
  obtain ⟨E, a, _, cost, cov, info⟩ := cheap_index fit (fun _ _ => Off.inf ha)
    ((null_iff_off fit ha).mp hz) he
  have h (i) := (info i).1.on (info i).2.2.inf_eq_bot
  exact ⟨E, a, cost, cov, remove_of_cover cov h, h⟩

end TailLaw
end
end LocaleLean.Integration
