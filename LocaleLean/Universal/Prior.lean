/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.CantorSpace
import LocaleLean.Universal.Machine
import LocaleLean.Universal.Merging

/-! # Solomonoff's prior

The *law* of a monotone machine is the law of what it prints when its tape is a sequence of fair
coin flips. A bit that is never printed is recorded as `none`, so this is a probability law on
sequences over three symbols. Solomonoff's `prior` is the law of the universal machine.

* `isUniversalLaw_prior`: the prior is the law of a machine, and it dominates the law of every
  machine up to a constant. So the results on universal laws apply to it.
* `law_branch`: reading one more bit first mixes two laws in equal parts.
* `isUniversalLaw_branch`: this keeps a law universal.
-/

open scoped ENNReal
open MeasureTheory TopologicalSpace SigmaSublocale SigmaValuation
open Nat.Partrec (Code)

namespace Universal

/-- The three symbols: a bit, or `none` for a bit that is never printed. -/
scoped instance : MeasurableSpace (Option Bool) := ⊤
scoped instance : DiscreteMeasurableSpace (Option Bool) := ⟨fun _ => trivial⟩
scoped instance : TopologicalSpace (Option Bool) := ⊥
scoped instance : DiscreteTopology (Option Bool) := ⟨rfl⟩

/-- The law of the tape. -/
noncomputable abbrev coins : Measure (ℕ → Bool) := CantorSpace.cantorMeasure

/-- Put a bit in front of a tape. -/
def cons (b : Bool) (τ : ℕ → Bool) : ℕ → Bool
  | 0 => b
  | n + 1 => τ n

theorem measurable_cons (b : Bool) : Measurable (cons b) :=
  measurable_pi_iff.mpr fun n => by
    cases n with
    | zero => exact measurable_const
    | succ n => exact measurable_pi_apply n

theorem pre_cons (b : Bool) (τ : ℕ → Bool) (n : ℕ) : pre (cons b τ) (n + 1) = b :: pre τ n := by
  simp [pre, List.range_succ_eq_map, cons, Function.comp_def]

theorem half_apply {X : Type*} [MeasurableSpace X] (P Q : Measure X) (s : Set X) :
    ((2⁻¹ : ℝ≥0∞) • P + (2⁻¹ : ℝ≥0∞) • Q) s = 2⁻¹ * P s + 2⁻¹ * Q s := rfl

/-- **Flip the first coin, then the others.** -/
theorem coins_eq : coins = (2⁻¹ : ℝ≥0∞) • coins.map (cons true) +
    (2⁻¹ : ℝ≥0∞) • coins.map (cons false) := by
  symm
  refine Measure.eq_infinitePi _ fun s t mt => ?_
  classical
  let u : ℕ → Set Bool := fun i => if i ∈ s then t i else Set.univ
  have mu i : MeasurableSet (u i) := .of_discrete
  obtain ⟨N, hN⟩ := s.exists_nat_subset_range
  have e : Set.pi (s : Set ℕ) t = Set.pi (Finset.range (N + 1) : Set ℕ) u := by
    ext τ
    simp only [Set.mem_pi, Finset.mem_coe, u]
    constructor
    · intro h i _
      split_ifs with k
      exacts [h i k, trivial]
    · intro h i k
      have := h i (Finset.range_mono (Nat.le_succ N) (hN k))
      rwa [ite_eq_left k] at this
  have prod : ∏ i ∈ s, CantorSpace.fairCoin (t i) =
      ∏ i ∈ Finset.range (N + 1), CantorSpace.fairCoin (u i) := by
    rw [← Finset.prod_subset (hN.trans (Finset.range_mono (Nat.le_succ N)))
      fun i _ k => by simp only [u, k, ite_false]; exact measure_univ]
    exact Finset.prod_congr rfl fun i k => by simp [u, k]
  have me : MeasurableSet (Set.pi (Finset.range (N + 1) : Set ℕ) u) :=
    .pi (Set.to_countable _) fun i _ => mu i
  have half (b : Bool) : coins.map (cons b) (Set.pi (Finset.range (N + 1) : Set ℕ) u) =
      (if b ∈ u 0 then 1 else 0) * ∏ i ∈ Finset.range N, CantorSpace.fairCoin (u (i + 1)) := by
    rw [Measure.map_apply (measurable_cons b) me]
    split_ifs with k
    · rw [one_mul, ← Measure.infinitePi_pi _ fun i _ => mu (i + 1)]
      congr 1
      ext τ
      simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Finset.mem_range]
      constructor
      · exact fun h i hi => h (i + 1) (Nat.succ_lt_succ hi)
      · rintro h (_ | i) hi
        exacts [k, h i (Nat.lt_of_succ_lt_succ hi)]
    · rw [zero_mul]
      convert measure_empty (μ := coins)
      refine Set.eq_empty_of_forall_notMem fun τ h => k ?_
      exact Set.mem_pi.mp h 0 (by simp)
  have two (S : Set Bool) : CantorSpace.fairCoin S =
      2⁻¹ * (if true ∈ S then 1 else 0) + 2⁻¹ * (if false ∈ S then 1 else 0) := by
    rw [← MeasureTheory.Measure.tsum_indicator_apply_singleton _ S .of_discrete, tsum_fintype]
    simp [Set.indicator_apply, CantorSpace.fairCoin_singleton]
  rw [e, prod, Finset.prod_range_succ', two (u 0), half_apply, half, half]
  ring

/-! ### The law of a machine -/

theorem measurable_out {F : List Bool → ℕ → Option Bool} (hF : IsMachine F) :
    Measurable (out F) := by
  refine measurable_pi_iff.mpr fun i => ?_
  have key (b : Bool) : MeasurableSet {τ | out F τ i = some b} := by
    simp only [out_eq_some hF, Set.ofPred_exists]
    exact .iUnion fun n => firstTerms.le n _ ⟨{w | F w i = some b}, trivial, rfl⟩
  refine measurable_to_countable' fun o => ?_
  cases o with
  | some b => exact key b
  | none =>
    convert ((key true).union (key false)).compl
    ext τ
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_compl_iff, Set.mem_union,
      Set.mem_ofPred_eq]
    rcases out F τ i with _ | _ | _ <;> simp

/-- The law of what the machine prints on a tape of coin flips. -/
noncomputable def law (F : List Bool → ℕ → Option Bool) : Measure (ℕ → Option Bool) :=
  coins.map (out F)

theorem isProbabilityMeasure_law {F : List Bool → ℕ → Option Bool} (hF : IsMachine F) :
    IsProbabilityMeasure (law F) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_out hF).aemeasurable).mpr inferInstance

/-- The class of all laws of machines. -/
def Laws : Set (Measure (ℕ → Option Bool)) := {P | ∃ F, IsMachine F ∧ law F = P}

/-- **Solomonoff's prior**: the law of the universal machine. -/
noncomputable def prior : Measure (ℕ → Option Bool) := law universal

instance : IsProbabilityMeasure prior := isProbabilityMeasure_law isMachine_universal

theorem out_branch {F G : List Bool → ℕ → Option Bool} (hF : IsMachine F) (hG : IsMachine G)
    (b : Bool) (τ : ℕ → Bool) : out (branch F G) (cons b τ) = bif b then out F τ else out G τ := by
  have key {H : List Bool → ℕ → Option Bool} (hH : IsMachine H)
      (e : ∀ w i, branch F G (b :: w) i = H w i) : out (branch F G) (cons b τ) = out H τ := by
    refine out_congr (isMachine_branch hF hG) hH fun i a => ⟨?_, ?_⟩
    · rintro ⟨_ | n, h⟩
      · cases h
      · rw [pre_cons, e] at h
        exact ⟨n, h⟩
    · rintro ⟨n, h⟩
      exact ⟨n + 1, by rw [pre_cons, e, h]⟩
  cases b
  · exact key hG fun _ _ => rfl
  · exact key hF fun _ _ => rfl

/-- **Reading one more bit first mixes two laws in equal parts.** -/
theorem law_branch {F G : List Bool → ℕ → Option Bool} (hF : IsMachine F) (hG : IsMachine G) :
    law (branch F G) = (2⁻¹ : ℝ≥0∞) • law F + (2⁻¹ : ℝ≥0∞) • law G := by
  have m := measurable_out (isMachine_branch hF hG)
  have t : out (branch F G) ∘ cons true = out F := funext fun τ => out_branch hF hG true τ
  have f : out (branch F G) ∘ cons false = out G := funext fun τ => out_branch hF hG false τ
  rw [law, coins_eq, Measure.map_add _ _ m, Measure.map_smul, Measure.map_smul,
    Measure.map_map m (measurable_cons _), Measure.map_map m (measurable_cons _), t, f]
  · rfl
  all_goals exact m.aemeasurable

theorem smul_le_smul_law {P Q : Measure (ℕ → Option Bool)} (h : P ≤ Q) (c : ℝ≥0∞) :
    c • P ≤ c • Q := fun s => mul_le_mul_right (h s) c

theorem le_two_smul {P Q R : Measure (ℕ → Option Bool)}
    (h : R = (2⁻¹ : ℝ≥0∞) • P + (2⁻¹ : ℝ≥0∞) • Q) : P ≤ (2 : ℝ≥0∞) • R ∧ Q ≤ (2 : ℝ≥0∞) • R := by
  have e : (2 : ℝ≥0∞) • R = P + Q := by
    rw [h, smul_add, smul_smul, smul_smul, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top,
      one_smul, one_smul]
  rw [e]
  exact ⟨Measure.le_add_right le_rfl, Measure.le_add_left le_rfl⟩

theorem law_run_le (c k : ℕ) :
    law (run (Denumerable.ofNat Code (k + c))) ≤ (2 ^ (c + 1) : ℝ≥0∞) • law (universalFrom k) := by
  have h (k : ℕ) := le_two_smul (universalFrom_eq k ▸
    law_branch (isMachine_universalFrom (k + 1)) (isMachine_run (Denumerable.ofNat Code k)))
  induction c generalizing k with
  | zero => simpa using (h k).2
  | succ c ih =>
    have := ih (k + 1)
    rw [Nat.add_assoc, Nat.add_comm 1] at this
    refine this.trans ?_
    rw [pow_succ _ (c + 1), mul_smul]
    exact smul_le_smul_law (h k).1 _

/-- **Solomonoff's prior is universal**: it is the law of a machine, and it dominates the law of
every machine up to a constant. The constant is `2 ^ (c + 1)` for a machine with program `c`. -/
theorem isUniversalLaw_prior : IsUniversalLaw Laws prior := by
  refine ⟨⟨_, isMachine_universal, rfl⟩, ?_⟩
  rintro _ ⟨F, hF, rfl⟩
  obtain ⟨c, hc⟩ := exists_run hF
  refine ⟨2 ^ (Encodable.encode c + 1), by simp, ?_⟩
  have := law_run_le (Encodable.encode c) 0
  rw [Nat.zero_add, Denumerable.ofNat_encode] at this
  rwa [law, ← hc]

theorem law_print {ω : ℕ → Bool} (h : Computable ω) :
    law (fun _ i => some (ω i)) = Measure.dirac fun i => some (ω i) := by
  have : out (fun _ i => some (ω i)) = fun _ i => some (ω i) := by
    funext τ i
    exact (out_eq_some (isMachine_print h)).mpr ⟨0, rfl⟩
  rw [law, this, Measure.map_const, measure_univ, one_smul]

/-- Mixing in the law of a machine keeps a law universal. -/
theorem isUniversalLaw_branch {F G : List Bool → ℕ → Option Bool} (hF : IsMachine F)
    (hG : IsMachine G) (u : IsUniversalLaw Laws (law G)) :
    IsUniversalLaw Laws (law (branch F G)) := by
  refine ⟨⟨_, isMachine_branch hF hG, rfl⟩, fun P hP => ?_⟩
  obtain ⟨c, hc, h⟩ := u.2 P hP
  refine ⟨c * 2, ENNReal.mul_ne_top hc ENNReal.ofNat_ne_top, h.trans ?_⟩
  rw [mul_smul]
  exact smul_le_smul_law (le_two_smul (law_branch hF hG)).2 _

end Universal
