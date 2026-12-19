/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/

import LocaleLean.Integration.SmallCells
import LocaleLean.Integration.LocalDeadlines

/-! # Finding a large conditional price that can become small again

For any arbitrarily late set of indices and any positive tolerance,
some clopen bet is very likely at a late stage and cheap arbitrarily
often within that set of indices. Otherwise we can build arbitrarily
many disjoint bets each of which has to remain expensive there.
-/

open scoped ENNReal Topology
namespace LocaleLean.Integration.AtZero
open SigmaCompleteLattice SigmaValuation Filter
open SigmaSublocale (openSub IsFitted)
noncomputable section
variable {X : Type*} [SigmaFrame X] {μ : SigmaValuation X} [IsFiniteValuation μ]
  {ν : SigmaValuation X} [IsProbabilityValuation ν] {U V : ℕ → X}

theorem price_sup_le (A B W : X) :
    price μ (A ⊔ B) W ≤ price μ A W + price μ B W := by
  unfold price
  rw [inf_sup_left, ← add_div]
  exact div_le_div_of_nonneg_right (mass_sup_le μ _ _) ENNReal.toReal_nonneg

theorem price_sup_disjoint {A B : X} (d : Disjoint A B) (W : X) :
    price μ (A ⊔ B) W = price μ A W + price μ B W := by
  have h := μ.map_sup_of_Disjoint (d.mono (inf_le_right (a := W)) (inf_le_right (a := W)))
  unfold price
  rw [inf_sup_left, h, ENNReal.toReal_add (μ.measure_ne_top _) (μ.measure_ne_top _), add_div]

theorem small_later (lim : Tendsto (fun n => (μ (V n)).toReal) atTop (𝓝 0))
    (W : X) {t : ℝ} (pos : 0 < t) :
    ∀ᶠ n in atTop, price μ (V n) W < t := by
  have h := lim.div_const (μ W).toReal
  rw [zero_div] at h
  filter_upwards [h.eventually (gt_mem_nhds pos)] with n hn
  exact lt_of_le_of_lt (div_le_div_of_nonneg_right
    (ENNReal.toReal_mono (μ.measure_ne_top _) (μ.mono inf_le_right)) ENNReal.toReal_nonneg) hn

private theorem high_clopen (gen : ClopenGenerated X) {A : X} (pos : 0 < (μ A).toReal)
    {t : ℝ} (lt : t < 1) :
    ∃ C : Clopen X, C.elt ≤ A ∧ t < price μ C.elt A := by
  obtain ⟨D, m, eq⟩ := TailLaw.increasing_clopens gen A
  have h : Monotone (fun i => (D i).elt) := fun _ _ le => m le
  have lim : Tendsto (fun i => (μ (D i).elt).toReal) atTop (𝓝 (μ A).toReal) := by
    apply (ENNReal.tendsto_toReal (μ.measure_ne_top _)).comp
    rw [← eq, μ.σcontinuous h]
    exact tendsto_atTop_iSup (μ.mono.comp h)
  obtain ⟨i, hi⟩ := (lim.eventually (lt_mem_nhds (mul_lt_of_lt_one_left pos lt))).exists
  have le := (le_σSup (fun j => (D j).elt) i).trans_eq eq
  exact ⟨D i, le, by rw [price, inf_eq_right.mpr le, lt_div_iff₀ pos]; exact hi⟩

/-- Find one high-priced clopen inside a late report whose future price
can be made small along a prescribed unbounded set of indices. -/
theorem high_then_low (gen : ClopenGenerated X) (anti : Antitone V)
    (pos : ∀ n, 0 < (μ (V n)).toReal)
    (lim : Tendsto (fun n => (μ (V n)).toReal) atTop (𝓝 0))
    {P : ℕ → Prop} (freq : ∃ᶠ n in atTop, P n) (N : ℕ) {t δ : ℝ}
    (lt : t < 1) (small : 0 < δ) :
    ∃ j ≥ N, ∃ C : Clopen X, C.elt ≤ V j ∧ t < price μ C.elt (V j) ∧
      ∃ᶠ n in atTop, P n ∧ price μ C.elt (V n) < δ := by
  by_contra bad
  have keep (j : ℕ) (ge : N ≤ j) (C : Clopen X) (le : C.elt ≤ V j)
      (high : t < price μ C.elt (V j)) :
      ∀ᶠ n in atTop, P n → δ ≤ price μ C.elt (V n) := by
    have a := not_frequently.mp (fun h => bad ⟨j, ge, C, le, high, h⟩)
    exact a.mono fun n hn q => le_of_not_gt fun hh => hn ⟨q, hh⟩
  have stack (k : ℕ) : ∀ j ≥ N, ∃ C : Clopen X, C.elt ≤ V j ∧
      ∀ᶠ n in atTop, P n → k * δ ≤ price μ C.elt (V n) := by
    induction k with
    | zero =>
      intro j _
      exact ⟨⊥, bot_le, Eventually.of_forall fun n _ => by
        rw [Nat.cast_zero, zero_mul]
        exact div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg⟩
    | succ k ih =>
      intro j hj
      obtain ⟨A, sub, high⟩ := high_clopen gen (pos j) (show (1 + t) / 2 < 1 by linarith)
      obtain ⟨m, hm, low⟩ := ((eventually_ge_atTop j).and
        (small_later lim (V j) (show 0 < (1 - t) / 2 by linarith))).exists
      obtain ⟨B, cap, many⟩ := ih m (hj.trans hm)
      let E := A ⊓ Bᶜ
      have cover : A.elt ≤ E.elt ⊔ B.elt := by
        change A.elt ≤ (A.elt ⊓ B.compl) ⊔ B.elt
        rw [sup_inf_right, B.isCompl'.symm.sup_eq_top, inf_top_eq]
        exact le_sup_left
      have big : t < price μ E.elt (V j) := by
        have a := (price_mono (μ := μ) (W := V j) cover).trans (price_sup_le _ _ _)
        have b := (price_mono cap).trans_lt low
        linarith
      have d : Disjoint E.elt B.elt := B.isCompl'.symm.disjoint.mono_left inf_le_right
      have s : E.elt ≤ V j := inf_le_left.trans sub
      refine ⟨E ⊔ B, sup_le s (cap.trans (anti hm)), ?_⟩
      filter_upwards [keep j hj E s big, many] with n hn hq
      intro hn'
      change _ ≤ price μ (E.elt ⊔ B.elt) (V n)
      rw [price_sup_disjoint d, Nat.cast_succ, add_mul, one_mul, add_comm]
      exact add_le_add (hn hn') (hq hn')
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / δ)
  obtain ⟨C, _, high⟩ := stack k N le_rfl
  obtain ⟨n, hn, h⟩ := (freq.and_eventually high).exists
  exact (div_lt_iff₀ small).mp hk |>.not_ge ((h hn).trans (price_le_one μ _ (pos n)))

end
end LocaleLean.Integration.AtZero
