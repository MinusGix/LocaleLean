/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Measure.RecurrentChain
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-! # Recurrence from the expected number of returns

Let `prob m φ n s t` be the probability that the chain is in `t` after `n` steps
from `s`. Fix a state `o`. The chain almost surely visits every state from every
state exactly when every state can be reached from `o` and the sum over `n` of
`prob m φ n o o` is infinite (`visits_iff_sum`).

One direction is the Borel–Cantelli lemma. For the other, the events "the
last visit to `o` is at time `n`" are disjoint, and each has the
probability of being in `o` at time `n` times the probability of never coming back.
If the sum is infinite, the latter must be zero.
-/

open MeasureTheory Set Filter
open scoped ENNReal

namespace MarkovChain
variable {α S : Type*} [MeasurableSpace α] (m : Measure α) [IsProbabilityMeasure m]
  [Countable S] [MeasurableSpace S] [MeasurableSingletonClass S] {φ : α → S → S}

variable (φ) in
/-- The probability to be in `t` after `n` steps from `s`. -/
noncomputable def prob (n : ℕ) (s t : S) : ℝ≥0∞ :=
  samples m {ω | ((chain φ)^[n] (ω, s)).2 = t}

omit [Countable S] [MeasurableSpace S] [MeasurableSingletonClass S] in
theorem prob_zero [DecidableEq S] (s t : S) : prob m φ 0 s t = if s = t then 1 else 0 := by
  unfold prob
  split_ifs with h
  · rw [show {ω : ℕ → α | ((chain φ)^[0] (ω, s)).2 = t} = univ from eq_univ_of_forall fun _ => h,
      measure_univ]
  · rw [show {ω : ℕ → α | ((chain φ)^[0] (ω, s)).2 = t} = ∅ from
      eq_empty_of_forall_notMem fun _ => h, measure_empty]

variable (mφ : ∀ s, Measurable fun a => φ a s)

include mφ in
theorem measurable_visit (n : ℕ) (t : S) :
    MeasurableSet {z : (ℕ → α) × S | ((chain φ)^[n] z).2 = t} :=
  (measurable_snd.comp ((measurable_chain mφ).iterate n)) (measurableSet_singleton t)

include mφ in
theorem prob_succ (n : ℕ) (s t : S) :
    prob m φ (n + 1) s t = ∫⁻ a, prob m φ n (φ a s) t ∂m :=
  slice_preimage m mφ (measurable_visit mφ n t) s

include mφ in
/-- After a visit to `t` at a fixed time, the chain starts afresh from `t`. -/
theorem restart {Z : Set ((ℕ → α) × S)} (mZ : MeasurableSet Z) (n : ℕ) (s t : S) :
    samples m {ω | ((chain φ)^[n] (ω, s)).2 = t ∧ (chain φ)^[n] (ω, s) ∈ Z} =
      prob m φ n s t * samples m (slice Z t) := by
  classical
  induction n generalizing s with
  | zero =>
    rw [prob_zero]
    split_ifs with h
    · subst h
      rw [one_mul]
      exact congrArg _ (Set.ext fun ω => and_iff_right rfl)
    · rw [zero_mul]
      exact measure_mono_null (fun ω hω => h hω.1) measure_empty
  | succ n ih =>
    have mE : MeasurableSet {z : (ℕ → α) × S |
        ((chain φ)^[n] z).2 = t ∧ (chain φ)^[n] z ∈ Z} :=
      (measurable_visit mφ n t).inter (((measurable_chain mφ).iterate n) mZ)
    refine (slice_preimage m mφ mE s).trans ?_
    rw [prob_succ m mφ, ← lintegral_mul_const']
    · exact lintegral_congr fun a => ih (φ a s)
    · exact measure_ne_top _ _

/-- Samples and states from which `t` is never visited at a positive time. -/
def noReturn (φ : α → S → S) (t : S) : Set ((ℕ → α) × S) :=
  {z | ∀ n, ((chain φ)^[n + 1] z).2 ≠ t}

include mφ in
theorem measurable_noReturn (t : S) : MeasurableSet (noReturn φ t) := by
  have e : noReturn φ t = ⋂ n, {z | ((chain φ)^[n + 1] z).2 = t}ᶜ := by
    ext z; simp only [noReturn, mem_ofPred_eq, mem_iInter, mem_compl_iff, ne_eq]
  rw [e]
  exact .iInter fun n => (measurable_visit mφ (n + 1) t).compl

include mφ in
/-- If the expected number of returns is infinite, there is almost surely a return. -/
theorem noReturn_null {o : S} (sum : ∑' n, prob m φ n o o = ⊤) :
    samples m (slice (noReturn φ o) o) = 0 := by
  let E (n : ℕ) : Set (ℕ → α) :=
    {ω | ((chain φ)^[n] (ω, o)).2 = o ∧ (chain φ)^[n] (ω, o) ∈ noReturn φ o}
  have mE (n) : MeasurableSet (E n) :=
    measurable_slice ((measurable_visit mφ n o).inter
      (((measurable_chain mφ).iterate n) (measurable_noReturn mφ o))) o
  have dis : Pairwise (Function.onFun Disjoint E) := by
    have key {i j : ℕ} (lt : i < j) : Disjoint (E i) (E j) := by
      refine Set.disjoint_left.mpr fun ω hi hj => ?_
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt lt
      refine hi.2 k ?_
      rw [← Function.iterate_add_apply, show k + 1 + i = i + k + 1 by omega]
      exact hj.1
    intro i j ne
    rcases ne.lt_or_gt with h | h
    · exact key h
    · exact (key h).symm
  have total : ∑' n, prob m φ n o o * samples m (slice (noReturn φ o) o) ≤ 1 := by
    calc _ = ∑' n, samples m (E n) :=
          tsum_congr fun n => (restart m mφ (measurable_noReturn mφ o) n o o).symm
      _ = samples m (⋃ n, E n) := (measure_iUnion dis mE).symm
      _ ≤ 1 := prob_le_one
  rw [ENNReal.tsum_mul_right, sum] at total
  by_contra pos
  rw [ENNReal.top_mul pos] at total
  exact ENNReal.one_ne_top (top_unique total)

include mφ in
/-- **Recurrence from an infinite sum.** -/
theorem visits_of_sum {o : S} (reach : ∀ t, ∃ n, prob m φ n o t ≠ 0)
    (sum : ∑' n, prob m φ n o o = ⊤) : Visits m φ := by
  let N : Set ((ℕ → α) × S) := {z | ∀ n, ((chain φ)^[n] z).2 ≠ o}
  have mN : MeasurableSet N := by
    have e : N = ⋂ n, {z | ((chain φ)^[n] z).2 = o}ᶜ := by
      ext z; simp only [N, mem_ofPred_eq, mem_iInter, mem_compl_iff, ne_eq]
    rw [e]
    exact .iInter fun n => (measurable_visit mφ n o).compl
  -- there is almost surely no last visit to `o`
  have last (n : ℕ) : samples m {ω | ((chain φ)^[n] (ω, o)).2 = o ∧
      (chain φ)^[n] (ω, o) ∈ noReturn φ o} = 0 := by
    rw [restart m mφ (measurable_noReturn mφ o), noReturn_null m mφ sum, mul_zero]
  have later (n : ℕ) : samples m {ω | (chain φ)^[n] (ω, o) ∈ N} = 0 := by
    refine measure_mono_null (fun ω hω => ?_) (measure_iUnion_null last)
    -- take the last visit before time `n`
    let P (k : ℕ) : Prop := ((chain φ)^[k] (ω, o)).2 = o
    classical
    have hP : P (Nat.findGreatest P n) := Nat.findGreatest_spec (Nat.zero_le n) (rfl : P 0)
    refine mem_iUnion.mpr ⟨Nat.findGreatest P n, hP, fun k hk => ?_⟩
    rw [← Function.iterate_add_apply] at hk
    rcases le_or_gt (k + 1 + Nat.findGreatest P n) n with l | l
    · have := Nat.le_findGreatest (P := P) l hk
      omega
    · obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_lt l
      refine hω (j + 1) ?_
      rw [← Function.iterate_add_apply, show j + 1 + n = k + 1 + Nat.findGreatest P n by omega]
      exact hk
  have hit (t : S) : samples m (slice N t) = 0 := by
    obtain ⟨n, hn⟩ := reach t
    have k := restart m mφ mN n o t
    have z : samples m {ω | ((chain φ)^[n] (ω, o)).2 = t ∧ (chain φ)^[n] (ω, o) ∈ N} = 0 :=
      measure_mono_null (t := {ω | (chain φ)^[n] (ω, o) ∈ N}) (fun ω hω => hω.2) (later n)
    rw [z] at k
    exact (mul_eq_zero.mp k.symm).resolve_left hn
  -- a subharmonic function has its maximum at `o`, and so it is constant
  refine (trivial_iff_visits m mφ).mp ((trivial_iff_liouville m mφ).mpr fun h h1 sub => ?_)
  have max (s) : h s ≤ h o := by
    have z : slice (⋂ n, above φ h (h o) n) s ⊆ slice N s := fun ω hω n e => by
      have := mem_above.mp (mem_iInter.mp hω n) n le_rfl
      rw [e] at this
      exact lt_irrefl _ this
    refine (le_stay m mφ (θ := h o) h1 sub s).trans_eq ?_
    rw [measure_mono_null z (hit s), add_zero]
  have eq (t) : h t = h o := by
    obtain ⟨n, hn⟩ := reach t
    have fwd (n : ℕ) : ∀ s, h s = h o → prob m φ n s t ≠ 0 → h t = h o := by
      induction n with
      | zero =>
        intro s hs p
        classical
        rw [prob_zero] at p
        have : s = t := not_not.mp fun c => p (ite_eq_right c)
        exact this ▸ hs
      | succ n ih =>
        intro s hs p
        by_contra c
        refine p ?_
        rw [prob_succ m mφ]
        have full : ∀ᵐ a ∂m, h (φ a s) = h o := by
          have le : ∫⁻ a, h o ∂m ≤ ∫⁻ a, h (φ a s) ∂m := by
            rw [lintegral_const, measure_univ, mul_one, ← hs]
            exact sub s
          have mh : Measurable fun a => h (φ a s) := (Measurable.of_discrete (f := h)).comp (mφ s)
          exact ae_eq_of_ae_le_of_lintegral_le (.of_forall fun a => max _)
            (ne_top_of_le_ne_top ENNReal.one_ne_top
              ((lintegral_mono fun a => h1 _).trans_eq (by simp)))
            aemeasurable_const le
        exact (lintegral_congr_ae (full.mono fun a ha => not_not.mp fun q => c (ih _ ha q))).trans
          lintegral_zero
    exact fwd n o rfl hn
  exact fun s t => (eq s).trans (eq t).symm

include mφ in
/-- **Recurrence is an infinite expected number of returns.** -/
theorem visits_iff_sum (o : S) :
    Visits m φ ↔ (∀ t, ∃ n, prob m φ n o t ≠ 0) ∧ ∑' n, prob m φ n o o = ⊤ := by
  refine ⟨fun vis => ⟨fun t => ?_, ?_⟩, fun h => visits_of_sum m mφ h.1 h.2⟩
  · by_contra! z
    have k : ∀ᵐ ω ∂samples m, ∀ n, ((chain φ)^[n] (ω, o)).2 ≠ t :=
      ae_all_iff.mpr fun n => measure_eq_zero_iff_ae_notMem.mp (z n)
    obtain ⟨ω, ⟨n, hn⟩, h⟩ := ((vis o t).and k).exists
    exact h n hn
  · by_contra fin
    obtain ⟨ω, often, rare⟩ := ((vis.frequently m mφ o o).and (ae_eventually_notMem fin)).exists
    exact often rare

end MarkovChain
