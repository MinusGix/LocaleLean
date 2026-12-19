/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/

import LocaleLean.Integration.CountableLimits
import LocaleLean.Integration.DisagreementParity
import LocaleLean.Integration.RandomCantorPoint

/-! # Arbitrary binary patterns in prices of waiting-time bets

Suppose a total search is conditionally likely to miss each fixed
deadline. Along a common subsequence, predicates on its result can
follow any binary pattern to any prescribed accuracy. Two examples
are the first disagreement between independently random streams, and
the first deviation from a specified classical stream.
-/

open scoped ENNReal Topology
namespace LocaleLean.Integration.AtZero
open SigmaCompleteLattice SigmaValuation Filter
open SigmaSublocale (openSub IsFitted)
noncomputable section
variable {X : Type*} [SigmaFrame X] {μ : SigmaValuation X} [IsFiniteValuation μ]
  {ν : SigmaValuation X} [IsProbabilityValuation ν] {U V : ℕ → X}

/-- The subsequence is fixed before the binary pattern. Bets can be
restricted to answers larger than an arbitrary cutoff. -/
def Patterns (μ : SigmaValuation X) (V : ℕ → X) (T : Set ℕ →σ X) : Prop :=
  ∀ (N : ℕ) (e : ℕ → ℝ), (∀ i, 0 < e i) →
    ∃ t : ℕ → ℕ, StrictMono t ∧ ∀ P : Set ℕ, ∃ S : Set ℕ, S ⊆ Set.Ioi N ∧
      ∀ i, (i ∈ P → 1 - e i < price μ (T S) (V (t i))) ∧
        (i ∉ P → price μ (T S) (V (t i)) < e i)

theorem patterns (pos : ∀ n, 0 < (μ (V n)).toReal) (T : Set ℕ →σ X)
    (late : ∀ k, Tendsto (fun n => price μ (T (Set.Ioi k)) (V n)) atTop (𝓝 1)) :
    Patterns μ V T := by
  let Q (n : ℕ) := onReport μ (V n)
  have : ∀ n, IsProbabilityValuation (Q n) := fun n => onReport_prob μ (pos n)
  have lim (k : ℕ) :
      Tendsto (fun n => (Q n (T (Set.Iic k))).toReal) atTop (𝓝 0) := by
    have eq (n) : (Q n (T (Set.Iic k))).toReal = 1 - price μ (T (Set.Ioi k)) (V n) := by
      unfold Q
      rw [onReport_price, ← Set.compl_Iic]
      exact eq_sub_of_add_eq (price_add μ (Search.test T (Set.Iic k)) (pos n))
    simp_rw [eq]
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub (late k)
  intro N e ep
  simpa only [Q, onReport_price, sub_zero, zero_add] using Search.blocks Q T
    (f := fun _ => 0) (a := 0) lim (fun _ => le_rfl) N ep

end
end LocaleLean.Integration.AtZero

namespace CantorSpace.Joint
open LocaleLean.Integration AtZero Filter
noncomputable section

/-- For every cofinal approach to agreement in the joint quotient,
predicates on the first disagreement can track arbitrary patterns
on a common subsequence. Alternation gives both extreme limit points. -/
theorem disagreement_patterns {V : ℕ → JointOpens}
    (a : Approach jointLaw (fun n => project (matching n)) V) :
    Patterns jointLaw V firstDisagreement := by
  apply patterns a.pos
  intro k
  rw [tail_eq]
  exact tendsto_const_nhds.congr' ((a.certain
    (fun _ _ h => project.monotone (agree_anti h)) k).mono fun _ h => h.symm)

end
end CantorSpace.Joint

namespace CantorSpace.RareBlocks
open LocaleLean.Integration AtZero Filter SigmaCompleteLattice
noncomputable section

def deviates (x : ℕ → Bool) (k : ℕ) : Clopen RandomOpens :=
  ((prefixCylinder (fun i : Fin k => x i)).map randomMap)ᶜ

theorem deviates_mono (x : ℕ → Bool) : Monotone (fun k => (deviates x k).elt) := by
  intro i j h
  exact (deviates x j).isCompl'.le_left_iff.mpr
    ((deviates x i).isCompl'.disjoint.mono_right (matchWord_anti x h))

theorem deviates_cover (x : ℕ → Bool) : σSup (fun k => (deviates x k).elt) = ⊤ := by
  let F (k : ℕ) := (prefixCylinder (fun i : Fin k => x i)).compl
  have le : openCompl x ≤ σSup F := by
    intro y h
    obtain ⟨i, ne⟩ := Function.ne_iff.mp (show y ≠ x from h)
    apply (le_σSup F (i+1))
    intro e
    exact ne ((mem_prefix (fun j : Fin (i+1) => x j) y).mp e ⟨i, Nat.lt_succ_self _⟩)
  apply top_unique
  rw [← randomMap_openCompl x]
  exact (randomMap.monotone le).trans_eq (randomMap.map_σSup F)

/-- First prefix length witnessing deviation from a classical stream. -/
def firstDeviation (x : ℕ → Bool) : Set ℕ →σ RandomOpens :=
  Search.firstAnswer (deviates x) (deviates_cover x)

theorem firstDeviation_tail (x : ℕ → Bool) (k : ℕ) :
    firstDeviation x (Set.Ioi k) = matchWord x k :=
  Search.firstAnswer_tail _ _ (deviates_mono x) k

theorem deviation_patterns (x : ℕ → Bool) {V : ℕ → RandomOpens}
    (pos : ∀ n, 0 < (randomValuation (V n)).toReal)
    (lim : ∀ k, Tendsto (fun n => price randomValuation (matchWord x k) (V n)) atTop (𝓝 1)) :
    Patterns randomValuation V (firstDeviation x) :=
  patterns pos _ fun k => by rw [firstDeviation_tail]; exact lim k

/-- Fix binary prices on the null region first. Any announced countable
list of old clopen bets can then be imitated by one approach. On that
same approach other clopens follow arbitrary binary patterns. -/
theorem countable_and_patterns (x : ℕ → Bool) :
    let π := SigmaSublocale.Quotient.mkHom (infiniteLocus average)
    ∃ p : ClopenPrice (infiniteLocus average).Quotient, p.Binary ∧ (p.map π).cost ⊤ = 0 ∧
      ∀ C : ℕ → Clopen RandomOpens, ∃ V, Approach randomValuation neighborhoods V ∧
        (∀ i, Tendsto (fun n => price randomValuation (C i).elt (V n)) atTop
          (𝓝 (p.pay ((C i).map π)).toReal)) ∧
        (∀ k, Tendsto (fun n => price randomValuation (matchWord x k) (V n)) atTop (𝓝 1)) ∧
        Patterns randomValuation V (firstDeviation x) := by
  intro π
  obtain ⟨p, bin, yes, zero⟩ := binary_discount x
  refine ⟨p, bin, zero, fun C => ?_⟩
  let B (k : ℕ) := (prefixCylinder (fun i : Fin k => x i)).map randomMap
  let D (n : ℕ) := if (Nat.unpair n).1 = 0 then C (Nat.unpair n).2 else B (Nat.unpair n).2
  obtain ⟨V, a, lim⟩ := any_countable_prices (p.map π) D
  have l (k) : Tendsto (fun n => price randomValuation (matchWord x k) (V n)) atTop (𝓝 1) := by
    have h := lim (Nat.pair 1 k)
    rw [show D (Nat.pair 1 k) = B k by simp [D], show (p.map π).pay (B k) = 1 from yes k,
      ENNReal.toReal_one] at h
    exact h
  refine ⟨V, a, fun i => ?_, l, deviation_patterns x a.pos l⟩
  have h := lim (Nat.pair 0 i)
  rw [show D (Nat.pair 0 i) = C i by simp [D]] at h
  exact h

end
end CantorSpace.RareBlocks
