/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.BooleanDefect
import LocaleLean.Integration.CoinRows
import LocaleLean.Integration.TonelliPoint
import LocaleLean.Integration.AtomicLaws

/-! # Positive probabilities on a list of complemented atoms

On a coframe an atom need not detect a countable join. A complemented
atom detects even arbitrary joins. Give each atom in a sequence a
positive weight to build a σ-valuation. The construction applies to
region lattices without assuming that they are σ-frames.
-/

namespace SigmaValuation
open SigmaCompleteLattice
open scoped ENNReal
noncomputable section

section Atoms
variable {L : Type*} [Order.Coframe L] {p : L}

theorem atom_or {A B : L} (hp : IsAtom p) : p ≤ A ⊔ B ↔ p ≤ A ∨ p ≤ B := by
  refine ⟨fun h => ?_,fun h => h.elim (fun a => a.trans le_sup_left)
    (fun b => b.trans le_sup_right)⟩
  by_contra! miss
  have cut {Z : L} (n : ¬ p ≤ Z) : p ⊓ Z = ⊥ :=
    (hp.le_iff.mp inf_le_left).resolve_right (fun e => n (e.ge.trans inf_le_right))
  exact hp.ne_bot (by rw [← inf_eq_left.mpr h,inf_sup_left,cut miss.1,cut miss.2,sup_bot_eq])

theorem atom_sigma (hp : IsAtom p) (hc : IsComplemented p) (f : ℕ → L) :
    p ≤ σSup f ↔ ∃ n, p ≤ f n := by
  refine ⟨fun h => ?_,fun ⟨n,l⟩ => l.trans (le_σSup _ n)⟩
  obtain ⟨q,e⟩ := hc
  by_contra! miss
  have l : σSup f ≤ q := by
    apply σSup_le
    intro n
    exact e.le_right_iff.mpr (disjoint_iff.mpr
      ((hp.le_iff.mp inf_le_right).resolve_right fun k => miss n (k.ge.trans inf_le_left)))
  exact hp.ne_bot (e.disjoint.eq_bot_of_le (h.trans l))

open Classical in
def atAtom (hp : IsAtom p) (hc : IsComplemented p) : SigmaValuation L where
  toFun A := if p ≤ A then 1 else 0
  map_bot' := by simp [hp.ne_bot]
  monotone' := by
    intro A B l
    by_cases a : p ≤ A
    · simp [a,a.trans l]
    simp [a]
  modular' A B := by
    simp only [atom_or hp,le_inf_iff]
    by_cases a : p ≤ A <;> by_cases b : p ≤ B <;> simp [a,b]
  σcontinuous' f _ := by
    rw [atom_sigma hp hc]
    split
    next h =>
      obtain ⟨i,hi⟩ := h
      exact le_antisymm (le_iSup_of_le i (by simp [hi])) (iSup_le fun j => by split <;> simp)
    next h => simp [not_exists.mp h]

open Classical in
instance (hp : IsAtom p) (hc : IsComplemented p) : (atAtom hp hc).IsProbabilityValuation :=
  ⟨by change (if p ≤ ⊤ then (1 : ℝ≥0∞) else 0) = 1; simp⟩

end Atoms

open RowOpens (weight sum_weight)

variable {L : Type*} [SigmaCompleteLattice L]

def geometric (v : ℕ → SigmaValuation L) : SigmaValuation L where
  toFun A := ∑' i, weight i * v i A
  map_bot' := by simp
  monotone' := fun _ _ l => tsum_le_tsum fun i => mul_le_mul_right ((v i).mono l) _
  modular' A B := by
    rw [← tsum_add,← tsum_add]
    exact tsum_congr fun i => by rw [← mul_add,← mul_add,(v i).modular]
  σcontinuous' f hf := by
    let h (i n : ℕ) := weight i * v i (f n)
    have m (i) : Monotone (h i) :=
      fun _ _ l => mul_le_mul_right ((v i).mono (hf l)) _
    have eq (i) : weight i * v i (σSup f) = ⨆ n, h i n := by
      rw [(v i).σcontinuous hf,ENNReal.mul_iSup]
    simp_rw [eq,tsum_eq_iSup_sum,ENNReal.finsetSum_iSup_of_monotone m]
    exact iSup_comm

variable (v : ℕ → SigmaValuation L) [∀ i, (v i).IsProbabilityValuation]

instance : (geometric v).IsProbabilityValuation := by
  constructor
  change ∑' i, weight i * v i ⊤ = 1
  simp only [IsProbabilityValuation.measure_top,mul_one,sum_weight]

theorem geometric_strict {A B : L} (l : A ≤ B) (i : ℕ) (lt : v i A < v i B) :
    geometric v A < geometric v B := by
  have le (j) := mul_le_mul_right ((v j).mono l) (weight j)
  have strict : weight i * v i A < weight i * v i B :=
    ENNReal.mul_lt_mul_right (by simp [weight])
      (ENNReal.mul_ne_top (by simp) (ENNReal.pow_ne_top (by simp))) lt
  exact ENNReal.tsum_lt_tsum ((geometric v).measure_ne_top A) le strict

open Classical in
theorem atPoint {X : Type*} [SigmaFrame X] (x : Point X)
    (c : IsComplemented (SigmaSublocale.kernel x)) :
    (atAtom x.kernel_atom c).onOpens = dirac x := by
  apply SigmaValuation.ext
  intro u
  exact if_congr (x.kernel_le_open_iff u) rfl rfl

end
end SigmaValuation
