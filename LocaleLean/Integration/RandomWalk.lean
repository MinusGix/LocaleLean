/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.InfiniteRandom
import LocaleLean.Measure.RecurrentChain
import Mathlib.Topology.Metrizable.Urysohn

/-! # Random walks without points

A Markov chain with a countable set of states, driven by independent samples,
is one continuous map of the space of samples and states. Its measure counts
every state equally, and is infinite when there are infinitely many states. The
exit condition holds exactly when the chain almost surely visits every state
from every state (`exits_iff_visits`), and also exactly when every bounded
subharmonic function is constant (`exits_iff_liouville`).

On the random space of samples and states the following are then equivalent to
recurrence (`zero_one_iff_visits`, `minimal_iff_visits`): every region that the
chain sends into itself is null or everything; every nonempty region of this
kind is dense.

The walk on the integers driven by a coin has these properties exactly when the
coin is fair (`walk_exits_iff`). For the fair coin the proof is that a bounded
convex function on the integers is constant.
-/

open TopologicalSpace MeasureTheory SigmaValuation SigmaSublocale SigmaCompleteLattice
open scoped ENNReal

namespace MarkovChain
noncomputable section

section Topology
variable {α S : Type*} [TopologicalSpace α] [SecondCountableTopology α]
  [PseudoMetrizableSpace α] [MeasurableSpace α] [BorelSpace α]
  (m : Measure α) [IsProbabilityMeasure m]
  [Countable S] [TopologicalSpace S] [DiscreteTopology S] [MeasurableSpace S] [BorelSpace S]
  {φ : α → S → S} (cφ : ∀ s, Continuous fun a => φ a s)

omit [SecondCountableTopology α] [PseudoMetrizableSpace α] [MeasurableSpace α] [BorelSpace α]
  [Countable S] [MeasurableSpace S] [BorelSpace S] in
include cφ in
theorem continuous_chain : Continuous (chain φ) := by
  refine continuous_prod_of_discrete_right.mpr fun s => ?_
  exact (continuous_pi fun n => continuous_apply (n + 1)).prodMk
    ((cφ s).comp (continuous_apply 0))

/-- The chain as a continuous map. -/
def chainMap : C((ℕ → α) × S, (ℕ → α) × S) := ⟨chain φ, continuous_chain cφ⟩

omit [TopologicalSpace α] [SecondCountableTopology α] [PseudoMetrizableSpace α] [BorelSpace α] in
/-- States with all their samples have measure one. -/
theorem walkMeasure_state (s : S) : walkMeasure m S (Set.univ ×ˢ {s}) = 1 := by
  rw [Measure.prod_prod, measure_univ, Measure.count_singleton, one_mul]

instance : IsLocallyFiniteMeasure (walkMeasure m S) :=
  ⟨fun z => ⟨Set.univ ×ˢ {z.2}, (isOpen_univ.prod (isOpen_discrete _)).mem_nhds ⟨trivial, rfl⟩, by
    rw [walkMeasure_state]; exact ENNReal.one_lt_top⟩⟩

instance : (walkMeasure m S).OuterRegular := by
  obtain h | h := isEmpty_or_nonempty S
  · rw [Measure.eq_zero_of_isEmpty (walkMeasure m S)]
    infer_instance
  obtain ⟨e, he⟩ := exists_surjective_nat S
  refine Measure.OuterRegular.of_restrict (s := fun n => Set.univ ×ˢ {e n}) (fun n => ?_)
    (fun n => isOpen_univ.prod (isOpen_discrete _)) fun z _ => ?_
  · have : IsFiniteMeasure ((walkMeasure m S).restrict (Set.univ ×ˢ {e n})) :=
      ⟨by rw [Measure.restrict_apply_univ, walkMeasure_state]; exact ENNReal.one_lt_top⟩
    have : PseudoMetrizableSpace ((ℕ → α) × S) := inferInstance
    have : Measure.WeaklyRegular ((walkMeasure m S).restrict (Set.univ ×ˢ {e n})) := inferInstance
    infer_instance
  · obtain ⟨n, hn⟩ := he z.2
    exact Set.mem_iUnion.mpr ⟨n, trivial, hn.symm⟩

omit [MeasurableSpace α] [BorelSpace α] [MeasurableSpace S] [BorelSpace S] in
theorem fitted : IsFitted (Opens ((ℕ → α) × S)) := RegularFitted.isFitted_opens

theorem exits_iff_trivial :
    Exits (ofMeasure (walkMeasure m S)) (iterates (comapHom (chainMap cφ))) ↔ Trivial m φ := by
  rw [exits_iff_sets _ fitted (iterates_acting _) (mem_iterates (chainMap cφ))]
  exact forall₂_congr fun Z _ => imp_congr
    ⟨fun h => h 1, fun h n => h.iterate n⟩ Iff.rfl

/-- **The exit condition for a Markov chain is recurrence.** -/
theorem exits_iff_visits :
    Exits (ofMeasure (walkMeasure m S)) (iterates (comapHom (chainMap cφ))) ↔ Visits m φ :=
  (exits_iff_trivial m cφ).trans (trivial_iff_visits m fun s => (cφ s).measurable)

/-- **The exit condition in terms of functions on the states.** -/
theorem exits_iff_liouville :
    Exits (ofMeasure (walkMeasure m S)) (iterates (comapHom (chainMap cφ))) ↔ Liouville m φ :=
  (exits_iff_trivial m cφ).trans (trivial_iff_liouville m fun s => (cφ s).measurable)

theorem randomPart_chain (n : ℕ) : randomPart (ofMeasure (walkMeasure m S)) ≤
    pullback (iterates (comapHom (chainMap cφ)) n) (randomPart (ofMeasure (walkMeasure m S))) := by
  rw [randomPart_ofMeasure _ fitted]
  refine le_pullback_of_forall _ _ _ fun U V h => (aeSub_rel _).mpr ?_
  have k := ((quasi m fun s => (cφ s).measurable).iterate n).ae ((aeSub_rel _).mp h)
  refine k.mono fun z hz => ?_
  exact (mem_iterates (chainMap cφ) n U z).trans (hz.trans (mem_iterates (chainMap cφ) n V z).symm)

variable (S) in
/-- Samples and states, up to measure zero. -/
abbrev RandomChain := RandomSpace (ofMeasure (walkMeasure m S))

variable (S) in
/-- Its faithful law. -/
abbrev chainLaw : SigmaValuation (RandomChain S m) :=
  randomLaw fitted (exhausted_ofMeasure (walkMeasure m S))

/-- The powers of the chain on the random space. -/
abbrev randomChain (n : ℕ) : RandomChain S m →σ RandomChain S m :=
  randomMaps (randomPart_chain m cφ) n

theorem chainLaw_top : chainLaw S m ⊤ = Measure.count (Set.univ : Set S) := by
  change walkMeasure m S Set.univ = _
  rw [← Set.univ_prod_univ, Measure.prod_prod, measure_univ, one_mul]

/-- The random space has no points if single sample sequences are null. -/
theorem randomChain_no_points [T2Space α] [NullSingletonClass (samples m)] :
    IsEmpty (Point (RandomChain S m)) :=
  random_no_points (walkMeasure m S) fitted

/-- Samples and states from which `t` is visited. -/
def reach (t : S) : Opens ((ℕ → α) × S) :=
  ⟨{z | ∃ n, ((chain φ)^[n] z).2 = t}, by
    simp only [Set.ofPred_exists]
    exact isOpen_iUnion fun n => (isOpen_discrete {t}).preimage
      (continuous_snd.comp ((continuous_chain cφ).iterate n))⟩

theorem stable_reach (t : S) : Stable (randomChain m cφ)
    (closedSub (SigmaSublocale.Quotient.mk (randomPart (ofMeasure (walkMeasure m S)))
      (reach cφ t))) := by
  refine stable_closedSub.mpr fun k => ?_
  refine (SigmaSublocale.Quotient.mkHom
    (randomPart (ofMeasure (walkMeasure m S)))).monotone fun z hz => ?_
  obtain ⟨n, hn⟩ := (mem_iterates (chainMap cφ) k (reach cφ t) z).mp hz
  exact ⟨n + k, by rwa [Function.iterate_add_apply]⟩

/-- **The random chain is minimal exactly when it is recurrent.** -/
theorem minimal_iff_visits :
    (∀ Z : SigmaSublocale (RandomChain S m), Stable (randomChain m cφ) Z → Z ≠ ⊥ → IsDense Z) ↔
      Visits m φ := by
  constructor
  · intro min s t
    let W := SigmaSublocale.Quotient.mk (randomPart (ofMeasure (walkMeasure m S))) (reach cφ t)
    by_cases e : closedSub W = ⊥
    · have top : W = ⊤ := by
        have : (closedSub W).rel ⊥ ⊤ := by rw [e]; trivial
        have k : ⊥ ⊔ W = ⊤ ⊔ W := this
        rwa [bot_sup_eq, top_sup_eq] at k
      have k := (SigmaSublocale.Quotient.mk_eq_mk (Y := randomPart _) (b := ⊤)).mp top
      rw [randomPart_ofMeasure _ fitted] at k
      have a : ∀ᵐ z ∂walkMeasure m S, z ∈ reach cφ t :=
        ((aeSub_rel _).mp k).mono fun z hz => hz.mpr trivial
      have n := (walkMeasure_eq_zero m (reach cφ t).isOpen.measurableSet.compl).mp a s
      exact n
    · have d := min _ (stable_reach m cφ t) e
      have z : W = ⊥ := d.eq_bot (by
        change ⊥ ⊔ W = W ⊔ W
        rw [sup_idem, bot_sup_eq])
      have k := congrArg (chainLaw S m) z
      rw [SigmaValuation.map_bot] at k
      have big : walkMeasure m S (Set.univ ×ˢ {t}) ≤ 0 :=
        (measure_mono (s := Set.univ ×ˢ {t}) (t := (reach cφ t : Set ((ℕ → α) × S)))
          fun z hz => ⟨0, hz.2⟩).trans k.le
      rw [walkMeasure_state] at big
      exact (one_ne_zero (le_zero_iff.mp big)).elim
  · exact fun vis Z st ne => random_dense fitted (exhausted_ofMeasure _) (randomPart_chain m cφ)
      (iterates_acting _) ((exits_iff_visits m cφ).mpr vis) st ne

/-- **The zero-one law for the random chain is recurrence.** -/
theorem zero_one_iff_visits :
    (∀ Z : SigmaSublocale (RandomChain S m), Stable (randomChain m cφ) Z →
      (chainLaw S m).outerSub Z = 0 ∨ Z = ⊤) ↔ Visits m φ := by
  rw [← exits_iff_visits m cφ, ← exits_descend fitted (exhausted_ofMeasure _)
    (randomPart_chain m cφ),
    exits_iff (LocaleLean.Integration.Conditioning.fitted_quotient fitted _)
      (randomMaps_acting _ (iterates_acting _))]
  simp only [(randomLaw_exhausted fitted _).locallyNull_iff, randomLaw_faithful, top_le_iff]

end Topology

/-! ### A coin walk on the integers -/

/-- Up on heads, down on tails. -/
def step (b : Bool) (n : ℤ) : ℤ := if b then n + 1 else n - 1

/-- The position after `n` steps. -/
theorem position (ω : ℕ → Bool) (s : ℤ) (n : ℕ) : ((chain step)^[n] (ω, s)).2 =
    s + ∑ i ∈ Finset.range n, if ω i then (1 : ℤ) else -1 := by
  induction n generalizing ω s with
  | zero => rw [Finset.sum_range_zero, add_zero]; rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Finset.sum_range_succ', chain, ih, step]
    change _ + ∑ i ∈ Finset.range n, (if ω (i + 1) then (1 : ℤ) else -1) = _
    split <;> ring

/-- A bounded convex function on the integers is constant. -/
theorem convex_const {g : ℤ → ℝ} (g0 : ∀ n, 0 ≤ g n) (g1 : ∀ n, g n ≤ 1)
    (conv : ∀ n, 2 * g n ≤ g (n + 1) + g (n - 1)) (n : ℤ) : g (n + 1) = g n := by
  have up (k : ℕ) : g (n + 1) - g n ≤ g (n + k + 1) - g (n + k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have := conv (n + k + 1)
      rw [add_sub_cancel_right] at this
      push_cast
      rw [← add_assoc]
      linarith
  have down (k : ℕ) : g (n - k + 1) - g (n - k) ≤ g (n + 1) - g n := by
    induction k with
    | zero => simp
    | succ k ih =>
      have := conv (n - k)
      push_cast
      rw [show n - (k + 1 : ℤ) = n - k - 1 by ring, sub_add_cancel]
      linarith
  have far (k : ℕ) : k * (g (n + 1) - g n) ≤ g (n + k) - g n := by
    induction k with
    | zero => simp
    | succ k ih =>
      have := up k
      push_cast
      rw [← add_assoc]
      linarith
  have back (k : ℕ) : k * (g n - g (n + 1)) ≤ g (n - k + 1) - g (n + 1) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have := down (k + 1)
      push_cast at this ⊢
      rw [show n - (k + 1 : ℤ) + 1 = n - k by ring] at this ⊢
      have := down k
      linarith
  apply le_antisymm
  · by_contra! l
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / (g (n + 1) - g n))
    rw [div_lt_iff₀ (sub_pos.mpr l)] at hk
    linarith [far k, g1 (n + k), g0 n]
  · by_contra! l
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / (g n - g (n + 1)))
    rw [div_lt_iff₀ (sub_pos.mpr l)] at hk
    linarith [back k, g1 (n - k + 1), g0 (n + 1)]

section Coin
variable (m : Measure Bool) [IsProbabilityMeasure m]

omit [IsProbabilityMeasure m] in
theorem lintegral_step (h : ℤ → ℝ≥0∞) (n : ℤ) :
    ∫⁻ b, h (step b n) ∂m = m {true} * h (n + 1) + m {false} * h (n - 1) := by
  rw [lintegral_fintype, Fintype.sum_bool, mul_comm, mul_comm (h _)]
  rfl

/-- The two sides have total mass one. -/
theorem mass_add : m.real {true} + m.real {false} = 1 := by
  rw [← measureReal_union (by simp) (measurableSet_singleton _),
    show ({true} ∪ {false} : Set Bool) = Set.univ by ext b; cases b <;> simp, probReal_univ]

theorem fair_liouville (fair : m {true} = m {false}) : Liouville m step := by
  intro h h1 sub
  have fin (n) : h n ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (h1 n)
  have half : m.real {true} = 1 / 2 ∧ m.real {false} = 1 / 2 := by
    have a := mass_add m
    have b : m.real {true} = m.real {false} := congrArg ENNReal.toReal fair
    constructor <;> linarith
  have next (n : ℤ) : h (n + 1) = h n := by
    refine (ENNReal.toReal_eq_toReal_iff' (fin _) (fin _)).mp
      (convex_const (g := fun n => (h n).toReal) (fun _ => ENNReal.toReal_nonneg)
        (fun n => ENNReal.toReal_mono ENNReal.one_ne_top (h1 n)) (fun n => ?_) n)
    have k := sub n
    rw [lintegral_step] at k
    have t (b) (j) : m {b} * h j ≠ ⊤ := ENNReal.mul_ne_top (measure_ne_top _ _) (fin j)
    have k := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨t _ _, t _ _⟩) k
    rw [ENNReal.toReal_add (t _ _) (t _ _), ENNReal.toReal_mul, ENNReal.toReal_mul] at k
    change (h n).toReal ≤ m.real {true} * _ + m.real {false} * _ at k
    rw [half.1, half.2] at k
    linarith
  have zero (n : ℤ) : h n = h 0 := by
    induction n using Int.induction_on with
    | zero => rfl
    | succ n ih => exact (next _).trans ih
    | pred n ih => rw [← ih, ← next (-n - 1), sub_add_cancel]
  exact fun s t => (zero s).trans (zero t).symm

/-- The chance of escape for a walk with drift grows on average. -/
theorem drift {P Q : ℝ} (hQ : 0 ≤ Q) (lt : Q < P) (one : P + Q = 1) (n : ℤ) :
    1 - (Q / P) ^ n.toNat ≤
      P * (1 - (Q / P) ^ (n + 1).toNat) + Q * (1 - (Q / P) ^ (n - 1).toNat) := by
  have hP : 0 < P := hQ.trans_lt lt
  have r0 : 0 ≤ Q / P := div_nonneg hQ hP.le
  have r1 : Q / P ≤ 1 := (div_le_one hP).mpr lt.le
  have pos (k : ℕ) : 0 ≤ 1 - (Q / P) ^ k := sub_nonneg.mpr (pow_le_one₀ r0 r1)
  rcases le_or_gt n 0 with l | l
  · rw [Int.toNat_of_nonpos l, pow_zero, sub_self]
    exact add_nonneg (mul_nonneg hP.le (pos _)) (mul_nonneg hQ (pos _))
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 1 := ⟨(n - 1).toNat, by omega⟩
    rw [show ((k : ℤ) + 1 + 1).toNat = k + 2 by omega, show ((k : ℤ) + 1).toNat = k + 1 by omega,
      show ((k : ℤ) + 1 - 1).toNat = k by omega]
    have e : P * (Q / P) = Q := mul_div_cancel₀ Q hP.ne'
    generalize Q / P = r at *
    subst e
    refine le_of_eq ?_
    rw [pow_succ, pow_succ, pow_succ]
    linear_combination (-(1 : ℝ) + r ^ k * r) * one

theorem fair_of_liouville (lio : Liouville m step) : m {true} = m {false} := by
  have one := mass_add m
  have key {x y : Bool} (lt : m.real {y} < m.real {x}) (sum : m.real {x} + m.real {y} = 1)
      (e : ℤ → ℤ) (inj : e 0 = 0 ∧ e (e 1) = 1)
      (avg : ∀ h : ℤ → ℝ≥0∞, ∀ n, ∫⁻ b, h (e (step b n)) ∂m =
        m {x} * h (e n + 1) + m {y} * h (e n - 1)) : False := by
    let r := m.real {y} / m.real {x}
    have hP : 0 < m.real {x} := measureReal_nonneg.trans_lt lt
    have r0 : 0 ≤ r := div_nonneg measureReal_nonneg hP.le
    have r1 : r < 1 := (div_lt_one hP).mpr lt
    let f (n : ℤ) : ℝ := 1 - r ^ n.toNat
    have f0 (n) : 0 ≤ f n := sub_nonneg.mpr (pow_le_one₀ r0 r1.le)
    have k := lio (fun n => ENNReal.ofReal (f (e n)))
      (fun n => ENNReal.ofReal_le_one.mpr (sub_le_self _ (pow_nonneg r0 _))) (fun n => by
        rw [avg (fun n => ENNReal.ofReal (f n)) n, ← ofReal_measureReal, ← ofReal_measureReal,
          ← ENNReal.ofReal_mul measureReal_nonneg, ← ENNReal.ofReal_mul measureReal_nonneg,
          ← ENNReal.ofReal_add (mul_nonneg measureReal_nonneg (f0 _))
            (mul_nonneg measureReal_nonneg (f0 _))]
        exact ENNReal.ofReal_le_ofReal (drift measureReal_nonneg lt sum (e n))) 0 (e 1)
    simp only [inj.1, inj.2, f, Int.toNat_zero, Int.toNat_one, pow_zero, pow_one, sub_self,
      ENNReal.ofReal_zero] at k
    exact absurd k.symm (ENNReal.ofReal_pos.mpr (sub_pos.mpr r1)).ne'
  have eq : m.real {true} = m.real {false} := by
    rcases lt_trichotomy (m.real {true}) (m.real {false}) with l | l | l
    · refine (key l ((add_comm _ _).trans one) (fun n => -n) ⟨neg_zero, neg_neg 1⟩
        fun h n => ?_).elim
      rw [lintegral_step m (fun n => h (-n)), add_comm, neg_sub, neg_add, ← sub_eq_add_neg,
        sub_eq_neg_add 1 n, add_comm (-n)]
    · exact l
    · exact (key l one id ⟨rfl, rfl⟩ fun h n => lintegral_step m h n).elim
  exact (ENNReal.toReal_eq_toReal_iff' (MeasureTheory.measure_ne_top _ _)
    (MeasureTheory.measure_ne_top _ _)).mp eq

theorem step_continuous (n : ℤ) : Continuous fun b => step b n := continuous_of_discreteTopology

/-- **The coin walk satisfies the exit condition exactly when the coin is fair.** -/
theorem walk_exits_iff : Exits (ofMeasure (walkMeasure m ℤ))
    (iterates (comapHom (chainMap step_continuous))) ↔ m {true} = m {false} :=
  (exits_iff_liouville m step_continuous).trans ⟨fair_of_liouville m, fair_liouville m⟩

/-- **The coin walk visits every integer from every integer exactly when the coin
is fair.** -/
theorem walk_visits_iff : Visits m step ↔ m {true} = m {false} :=
  (exits_iff_visits m step_continuous).symm.trans (walk_exits_iff m)

/-- **The fair walk returns infinitely often.** This classical fact comes out of
the convexity argument. -/
theorem fair_returns (fair : m {true} = m {false}) : ∀ᵐ ω ∂samples m,
    ∃ᶠ n in Filter.atTop, ∑ i ∈ Finset.range n, (if ω i then (1 : ℤ) else -1) = 0 := by
  refine (((walk_visits_iff m).mpr fair).frequently m (fun s => (step_continuous s).measurable)
    0 0).mono fun ω h => h.mono fun n hn => ?_
  rwa [position, zero_add] at hn

/-- Single sequences of tosses are null unless the coin always lands the same way. -/
theorem samples_no_atoms (ht : m {true} ≠ 0) (hf : m {false} ≠ 0) :
    NullSingletonClass (samples m) := by
  have less (b : Bool) : m {b} < 1 := by
    refine lt_of_le_of_ne prob_le_one fun e => ?_
    have k := (prob_compl_eq_zero_iff (measurableSet_singleton b)).mpr e
    cases b
    · exact ht (measure_mono_null (by simp) k)
    · exact hf (measure_mono_null (by simp) k)
  let r := max (m {true}) (m {false})
  have r1 : r < 1 := max_lt (less _) (less _)
  have bound (n : ℕ) : ∀ ω : ℕ → Bool, samples m {ω} ≤ r ^ n := by
    induction n with
    | zero => exact fun ω => prob_le_one.trans_eq (pow_zero r).symm
    | succ n ih =>
      intro ω
      have e (a : Bool) : samples m {η | cons a η ∈ ({ω} : Set (ℕ → Bool))} ≤
          ({ω 0} : Set Bool).indicator (fun _ => r ^ n) a := by
        by_cases h : a = ω 0
        · rw [Set.indicator_of_mem h]
          refine (measure_mono fun η hη => ?_).trans (ih (tail ω))
          exact congrArg tail (show cons a η = ω from hη)
        · rw [Set.indicator_of_notMem h, le_zero_iff]
          refine measure_mono_null (t := ∅) (fun η hη => h ?_) measure_empty
          exact congrFun (show cons a η = ω from hη) 0
      rw [samples_apply m (measurableSet_singleton ω)]
      refine (lintegral_mono e).trans ?_
      rw [lintegral_indicator (measurableSet_singleton _), setLIntegral_const, pow_succ]
      gcongr
      cases ω 0
      · exact le_max_right _ _
      · exact le_max_left _ _
  exact ⟨fun ω => le_zero_iff.mp (ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one r1)
    fun n => bound n ω)⟩

/-- The random space of the fair walk has no points. -/
theorem fair_no_points (fair : m {true} = m {false}) : IsEmpty (Point (RandomChain ℤ m)) := by
  have pos : m {true} ≠ 0 ∧ m {false} ≠ 0 := by
    have one := mass_add m
    constructor <;> intro z
    · simp [Measure.real, ← fair, z] at one
    · simp [Measure.real, fair, z] at one
  have := samples_no_atoms m pos.1 pos.2
  exact randomChain_no_points m

/-- **A region that the fair walk sends into itself is null or everything.** -/
theorem fair_zero_one (fair : m {true} = m {false}) {Z : SigmaSublocale (RandomChain ℤ m)}
    (st : Stable (randomChain m step_continuous) Z) : (chainLaw ℤ m).outerSub Z = 0 ∨ Z = ⊤ :=
  (zero_one_iff_visits m step_continuous).mpr ((walk_visits_iff m).mpr fair) Z st

end Coin

end
end MarkovChain
