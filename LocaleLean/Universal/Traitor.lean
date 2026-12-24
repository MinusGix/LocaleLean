/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Universal.Computable

/-! # A malign and a safe universal machine

`exists_misled_and_safe`: for every computable world `ω`, every time `T` and every `k` there are two
universal machines. The first is wrong about `ω` at time `T` with probability at least
`1 - 2 ^ (-k)`. The second is never wrong about `ω` with probability more than `2 ^ (-k)`. Up to
time `T` the two give the same probability to every word.

The first machine reads some bits of its tape. Unless they are all zeros it prints a traitor, which
copies `ω` before time `T` and then departs from it. The second machine prints `ω` instead.
-/

open scoped ENNReal
open MeasureTheory

namespace Universal
open Semimeasure (world)

/-- The predictor of a machine. -/
noncomputable def predictor {F : List Bool → ℕ → Option Bool} (hF : IsMachine F) : Semimeasure :=
  @bits (law F) (isProbabilityMeasure_law hF)

theorem predictor_branch {F G : List Bool → ℕ → Option Bool} (hF : IsMachine F) (hG : IsMachine G)
    (x : List Bool) : (predictor (isMachine_branch hF hG)).mass x =
      1 / 2 * (predictor hF).mass x + 1 / 2 * (predictor hG).mass x := by
  have := isProbabilityMeasure_law hF
  have := isProbabilityMeasure_law hG
  change (law (branch F G)).real _ = 1 / 2 * (law F).real _ + 1 / 2 * (law G).real _
  rw [measureReal_def, law_branch hF hG, half_apply, ENNReal.toReal_add
    (ENNReal.mul_ne_top (by simp) (MeasureTheory.measure_ne_top _ _))
    (ENNReal.mul_ne_top (by simp) (MeasureTheory.measure_ne_top _ _)),
    ENNReal.toReal_mul, ENNReal.toReal_mul]
  simp [measureReal_def]

theorem predictor_print {ω : ℕ → Bool} (h : Computable ω) (x : List Bool) :
    (predictor (isMachine_print h)).mass x = (world ω).mass x := by
  change (law fun _ i => some (ω i)).real _ = _
  rw [measureReal_def, law_print h, Measure.dirac_apply' _ (measurableSet_cyl _)]
  have e : (fun i => some (ω i)) ∈ cyl (x.map some) ↔ x = pre ω x.length := by
    change pre _ (x.map some).length = x.map some ↔ _
    rw [List.length_map, ← map_pre, (List.map_injective_iff.mpr (Option.some_injective _)).eq_iff,
      eq_comm]
  by_cases k : x = pre ω x.length
  · rw [Set.indicator_of_mem (e.mpr k)]
    exact (ite_eq_left k).symm
  · rw [Set.indicator_of_notMem fun m => k (e.mp m)]
    exact (ite_eq_right k).symm

/-- Read up to `k` bits. At the first one behave like `F`, after `k` zeros like `G`. -/
def stack (F G : List Bool → ℕ → Option Bool) : ℕ → List Bool → ℕ → Option Bool
  | 0 => G
  | k + 1 => branch F (stack F G k)

theorem isMachine_stack {F G : List Bool → ℕ → Option Bool} (hF : IsMachine F) (hG : IsMachine G) :
    ∀ k, IsMachine (stack F G k)
  | 0 => hG
  | k + 1 => isMachine_branch hF (isMachine_stack hF hG k)

theorem isUniversalLaw_stack {F G : List Bool → ℕ → Option Bool} (hF : IsMachine F)
    (hG : IsMachine G) (u : IsUniversalLaw Laws (law G)) :
    ∀ k, IsUniversalLaw Laws (law (stack F G k))
  | 0 => u
  | k + 1 => isUniversalLaw_branch hF (isMachine_stack hF hG k) (isUniversalLaw_stack hF hG u k)

theorem predictor_stack {F G : List Bool → ℕ → Option Bool} (hF : IsMachine F) (hG : IsMachine G)
    (k : ℕ) (x : List Bool) : (predictor (isMachine_stack hF hG k)).mass x =
      (1 - (1 / 2) ^ k) * (predictor hF).mass x + (1 / 2) ^ k * (predictor hG).mass x := by
  induction k with
  | zero =>
    change (predictor hG).mass x = _
    ring
  | succ k ih =>
    refine (predictor_branch hF (isMachine_stack hF hG k) x).trans ?_
    rw [ih]
    ring

/-- The predictor that gives weight `1 - 2 ^ (-k)` to one computable sequence. -/
theorem predictor_stack_print {ω : ℕ → Bool} (h : Computable ω) (k : ℕ) :
    predictor (isMachine_stack (isMachine_print h) isMachine_universal k) =
      Semimeasure.mix ((1 / 2) ^ k) (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
        (world ω) (predictor isMachine_universal) := by
  have e : (predictor (isMachine_stack (isMachine_print h) isMachine_universal k)).mass =
      (Semimeasure.mix ((1 / 2) ^ k) (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
        (world ω) (predictor isMachine_universal)).mass := by
    funext x
    rw [predictor_stack (isMachine_print h), predictor_print h]
    rfl
  exact Semimeasure.ext e

/-- **A malign and a safe universal machine that no test before time `T` tells apart.** -/
theorem exists_misled_and_safe {ω : ℕ → Bool} (h : Computable ω) (T k : ℕ) :
    ∃ (F G : List Bool → ℕ → Option Bool) (hF : IsMachine F) (hG : IsMachine G),
      IsUniversalLaw Laws (law F) ∧ IsUniversalLaw Laws (law G) ∧
      (∀ x : List Bool, x.length ≤ T → (predictor hF).mass x = (predictor hG).mass x) ∧
      1 - (1 / 2) ^ k ≤ (predictor hF).wrong ω T ∧
      ∀ t, (predictor hG).wrong ω t ≤ (1 / 2) ^ k := by
  let η : ℕ → Bool := fun i => bif decide (i = T) then not (ω i) else ω i
  have hη : Computable η := Computable.cond
    (Primrec.eq.decide.comp .id (.const T)).to_comp (Primrec.not.to_comp.comp h) h
  have same : ∀ i < T, ω i = η i := fun i hi => by simp [η, hi.ne]
  have ne : ω T ≠ η T := by simp [η]
  have p : (0 : ℝ) < (1 / 2) ^ (k + 1) := by positivity
  have q : ((1 : ℝ) / 2) ^ (k + 1) < 1 := pow_lt_one₀ (by norm_num) (by norm_num) (by omega)
  have r : ((1 : ℝ) / 2) ^ (k + 1) ≤ (1 / 2) ^ k :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ k)
  refine ⟨_, _, isMachine_stack (isMachine_print hη) isMachine_universal (k + 1),
    isMachine_stack (isMachine_print h) isMachine_universal (k + 1),
    isUniversalLaw_stack (isMachine_print hη) isMachine_universal isUniversalLaw_prior _,
    isUniversalLaw_stack (isMachine_print h) isMachine_universal isUniversalLaw_prior _, ?_⟩
  rw [predictor_stack_print hη, predictor_stack_print h]
  exact ⟨fun x hx => Semimeasure.same_before same p.le q.le hx,
    (sub_le_sub_left r 1).trans (Semimeasure.misled_by_traitor same ne p q),
    fun t => (Semimeasure.safe_for_world p.le q t).trans r⟩

end Universal
