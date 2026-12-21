/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/

import LocaleLean.Integration.AdaptedPrices
import LocaleLean.Integration.CheapAnswers

/-! # Prices of waiting times

The continuous real display of a natural number has layer integral
equal to its mean. On each report boundedness of the display means
a finite bound on the answer. Arbitrarily cheap such displays suffice
to test joint convergence after changing the finite observations.
-/

open scoped LocaleIntegral ENNReal
namespace LocaleLean.Integration
open SigmaValuation SigmaCompleteLattice Reals EventTask
noncomputable section
universe u
variable {X : Type u} [SigmaFrame X] {μ : SigmaValuation X}

namespace Search
open LowerFunction
variable (a : Set ℕ →σ X)

def asPrice : NonnegFunction X :=
  let h := display_mono a (show (fun _ => (0 : ℝ)) ≤ (fun n : ℕ => (n : ℝ)) from
    fun i => Nat.cast_nonneg i)
  ⟨a.comp (display (fun n : ℕ => (n : ℝ))), by rw [display_const] at h; exact h⟩

private theorem sum_above (n : ℕ) (q : ℚ) :
    (∑ i ∈ Finset.range n, step i (a {i})).above q =
      a {i : ℕ | q < 0 ∨ i < n ∧ q < i} := by
  induction n generalizing q with
  | zero =>
    rw [Finset.sum_range_zero, zero_above]
    split
    next h => rw [show {i : ℕ | q < 0 ∨ i < 0 ∧ q < i} = ⊤ by ext; simp [h], a.map_top]
    next h => rw [show {i : ℕ | q < 0 ∨ i < 0 ∧ q < i} = ⊥ by ext; simp [h], a.map_bot]
  | succ n ih =>
    rw [Finset.sum_range_succ, add_step_above, ih, ih, ← a.map_inf, ← a.map_sup]
    apply congrArg a
    ext i
    change (q < 0 ∨ i < n ∧ q < i) ∨ (i = n ∧ (q - n < 0 ∨ i < n ∧ q - n < i)) ↔
      q < 0 ∨ i < n+1 ∧ q < i
    by_cases e : i = n
    · subst i
      simp [sub_neg]
    simp [e, le_iff_lt_or_eq]

theorem asPrice_eq :
    (asPrice a).toLower = supSeq (fun n => ∑ i ∈ Finset.range n, step i (a {i})) := by
  ext q
  rw [supSeq_above]
  simp_rw [sum_above]
  rw [← a.map_σSup]
  change a (display (fun n : ℕ => (n : ℝ)) (upperRay q)) = _
  apply congrArg a
  ext i
  change pointOfReal i (upperRay q) ↔ i ∈ ⋃ n : ℕ, {i : ℕ | q < 0 ∨ i < n ∧ q < i}
  rw [pointOfReal_upperRay, Set.mem_iUnion]
  constructor
  · intro h
    exact ⟨i+1, Or.inr ⟨Nat.lt_succ_self _, by exact_mod_cast h⟩⟩
  rintro ⟨n, neg | ⟨_, h⟩⟩
  · exact_mod_cast neg.trans_le (Nat.cast_nonneg i)
  exact_mod_cast h

theorem integral_asPrice (μ : SigmaValuation X) :
    (∫ₗ (asPrice a).toLower ∂μ) = mean μ a := by
  rw [asPrice_eq, layerIntegral_supSeq_sum, mean]
  refine tsum_congr fun i => ?_
  rw [layerIntegral_step]
  simp

theorem integrable_iff : LayerIntegrable μ (asPrice a).toC ↔ mean μ a ≠ ⊤ := by
  rw [LayerIntegrable, abs_nonnegFunction, integral_asPrice]

theorem bounded_iff (V : X) :
    (∃ p q, V ≤ (asPrice a).toC (gen p q)) ↔ V ∈ finiteUnion (cells a) := by
  constructor
  · rintro ⟨p, q, sub⟩
    obtain ⟨n, above⟩ := exists_nat_gt q
    refine ⟨n, ?_⟩
    rw [cell_prefix]
    refine sub.trans (a.monotone ?_)
    intro i hi
    change pointOfReal i (gen p q) at hi
    rw [pointOfReal_gen] at hi
    exact_mod_cast (show (i : ℝ) < n from hi.2.trans (by exact_mod_cast above))
  rintro ⟨n, le⟩
  rw [cell_prefix] at le
  refine ⟨-1, n, le.trans (a.monotone ?_)⟩
  intro i hi
  change pointOfReal i (gen (-1) n)
  rw [pointOfReal_gen]
  change i < n at hi
  exact ⟨by push_cast; linarith [Nat.cast_nonneg (α := ℝ) i], by exact_mod_cast hi⟩

end Search

namespace ObservationFiltration
open Certification Search
open SigmaSublocale (IsFitted)
variable [IsFiniteValuation μ] (faith : Random.IsFaithful μ)
  {F : ObservationFiltration μ} {ε : ℝ}

include faith in
/-- Compress a search for a member of an increasing cover. An upper
bound on the new price still selects a member of the old cover. -/
theorem Generates.cheap_price (g : F.Generates) (pos : 0 < ε)
    {U : ℕ → X} (mono : Monotone U) (full : σSup U = ⊤) :
    ∃ a : Set ℕ →σ X, mean μ a < ENNReal.ofReal ε ∧
      ∀ V, (∃ p q, V ≤ (asPrice a).toC (gen p q)) → Supports U V := by
  obtain ⟨V, cov, sub⟩ := g.finite_cover full
  choose K c using fun i => (sub i).1.complemented
  let C (i) : Clopen X := ⟨V i, K i, c i⟩
  let a := firstAnswer C cov
  obtain ⟨b, cheap, _, eq⟩ := compress SigmaFrameHom.id faith a pos
  refine ⟨b, cheap, fun W bounds => ?_⟩
  have mem := (bounded_iff b W).mp bounds
  rw [eq] at mem
  obtain ⟨n, le⟩ := mem
  rw [show a = firstAnswer C cov by rfl, first_prefix] at le
  have h (n) : Supports U (partialSup V n) := by
    induction n with
    | zero => exact ⟨0, by simp⟩
    | succ n ih =>
      obtain ⟨i, earlier⟩ := ih
      obtain ⟨j, w⟩ := (sub n).2
      rw [partialSup_succ]
      exact ⟨max i j, sup_le (w.trans (mono (le_max_right i j)))
        (earlier.trans (mono (le_max_left i j)))⟩
  obtain ⟨i, bound⟩ := h n
  exact ⟨i, le.trans bound⟩

omit [IsFiniteValuation μ] in
theorem Generates.joint_of_locallyCompact (g : F.Generates) (lc : LocallyCompact X)
    {ι : Type*} (f : ι → C X) : JointlyBounded f := by
  let _ := g.basis.subcover
  obtain ⟨W, full, compact⟩ := lc.cover
  refine ⟨W, full, fun i j => ?_⟩
  let U (n : ℕ) := f j (gen (-n) n)
  have mono : Monotone U := fun _ _ h => (f j).monotone
    (gen_le_gen (neg_le_neg (by exact_mod_cast h)) (by exact_mod_cast h))
  have cov : ⊤ ≤ σSup U := by
    obtain ⟨p, q, full, _⟩ := short_intervals (show (0 : ℝ) < 1 by norm_num)
    rw [← (f j).map_top, ← full, (f j).map_σSup]
    apply σSup_le
    intro k
    obtain ⟨n, above⟩ := exists_nat_gt (max (-(p k)) (q k))
    apply le_trans _ (le_σSup U n)
    have h := (max_lt_iff.mp above).1
    exact (f j).monotone (gen_le_gen (by linarith) (max_lt_iff.mp above).2.le)
  obtain ⟨n, le⟩ := wayBelow_iff.mp (compact i) U mono cov
  exact ⟨_, _, le⟩

include faith in
/-- Any positive budget suffices. Every sequence of integer-valued
continuous prices below that mean can be made to converge on one
cover by adding finite tests iff the observer is locally compact. -/
theorem Generates.budgets_iff_locallyCompact (g : F.Generates) (fit : IsFitted X)
    (budget : ℕ → ℝ) (pos : ∀ i, 0 < budget i) :
    (∀ (a : ℕ → Set ℕ →σ X), (∀ i, mean μ (a i) < ENNReal.ofReal (budget i)) →
      ∃ (x : ℕ → L¹ₗ μ) (G : ObservationFiltration μ),
        (∀ i, (x i).Represents (asPrice (a i)).toC) ∧ F.Subordinate G ∧ G.CommonPrices x) ↔
      LocallyCompact X := by
  let _ := g.regular
  constructor
  · intro all
    apply (promotion_iff_locallyCompact g.basis).mp
    intro U mono cov
    choose a cheap force using fun i => g.cheap_price faith (pos i) (mono i) (cov i)
    obtain ⟨x, G, rep, le, ok⟩ := all a cheap
    obtain ⟨W, full, bounds⟩ := ok.bounded (le.generates g) fit faith rep
    exact ⟨W, full, fun j i => force i _ (bounds j i)⟩
  intro lc a cheap
  have int (i) := (integrable_iff (μ := μ) (a i)).mpr
    (ne_of_lt (lt_of_lt_of_le (cheap i) le_top))
  let x (i) := SignedLayer.mk (int i).parts
  have rep (i) : (x i).Represents (asPrice (a i)).toC := ⟨int i, rfl⟩
  obtain ⟨G, le, good⟩ := g.adapt_common faith rep (g.joint_of_locallyCompact lc _)
  exact ⟨x, G, rep, le, good⟩

include faith in
/-- It suffices to test sequences whose *total* expected payment
is smaller than any prescribed positive bound. -/
theorem Generates.cheap_iff_locallyCompact (g : F.Generates) (fit : IsFitted X) (pos : 0 < ε) :
    (∀ (a : ℕ → Set ℕ →σ X), (∑' i, mean μ (a i)) < ENNReal.ofReal ε →
      ∃ (x : ℕ → L¹ₗ μ) (G : ObservationFiltration μ),
        (∀ i, (x i).Represents (asPrice (a i)).toC) ∧ F.Subordinate G ∧ G.CommonPrices x) ↔
      LocallyCompact X := by
  constructor
  · intro all
    let w (i : ℕ) := ENNReal.ofReal (ε/2) * (2⁻¹ : ℝ≥0∞) ^ (i+1)
    have hw (i : ℕ) : 0 < (w i).toReal := by
      unfold w
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_pow,
        ENNReal.toReal_inv]
      simp only [ENNReal.toReal_ofNat]
      positivity
    have total : (∑' i, w i) = ENNReal.ofReal (ε / 2) := by
      unfold w
      simp_rw [pow_succ]
      rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, ENNReal.tsum_geometric_two,
        ENNReal.mul_inv_cancel, mul_one] <;> norm_num
    apply (g.budgets_iff_locallyCompact faith fit _ hw).mp
    intro a low
    apply all
    have le (i) := (low i).le.trans ENNReal.ofReal_toReal_le
    exact (tsum_le_tsum le).trans_lt (total.trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff pos).mpr (half_lt_self pos)))
  intro lc a low
  exact (g.budgets_iff_locallyCompact faith fit (fun _ => ε) (fun _ => pos)).mpr lc a
    fun i => (le_tsum (fun n => mean μ (a n)) i).trans_lt low

end ObservationFiltration

end
end LocaleLean.Integration
