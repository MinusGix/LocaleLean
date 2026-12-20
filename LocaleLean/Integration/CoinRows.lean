/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.SigmaSublocale.RowOpens
import LocaleLean.Integration.ObservableClassification

/-! # A countable disjoint sum of fair-coin copies

Assign row n probability 2^(-n-1). The resulting measured σ-frame
is isomorphic to the original one.
-/

open scoped ENNReal
open SigmaCompleteLattice SigmaValuation LocaleLean.Integration

/-- In a frame carrying a faithful valuation it is enough to find
one clopen witness for each failed comparison. -/
theorem LocaleLean.Integration.ClopenGenerated.of_separation {X : Type*} [SigmaFrame X]
    {μ : SigmaValuation X} (h : Random.IsFaithful μ)
    (sep : ∀ x y : X, (∀ c : Clopen X, c.elt ≤ x → c.elt ≤ y) → x ≤ y) :
    ClopenGenerated X := by
  intro x
  let S := {u | ∃ c : Clopen X, c.elt = u ∧ u ≤ x}
  obtain ⟨s,mem,cov⟩ := Conditioning.countable_join h S
  have each (i) : ∃ c : Clopen X, c.elt = s i ∧ s i ≤ x :=
    (mem i).elim id (fun eq => ⟨⊥,eq.symm,eq.le.trans bot_le⟩)
  choose c eq le using each
  refine ⟨c,?_⟩
  simp_rw [eq]
  exact le_antisymm (σSup_le _ _ le) (sep _ _ fun d l => cov _ ⟨d,rfl,l⟩)

namespace RowOpens
noncomputable section
variable {X : Type*} [SigmaFrame X]

def weight (i : ℕ) : ℝ≥0∞ := 2⁻¹ * (2⁻¹ : ℝ≥0∞)^i

theorem sum_weight : ∑' i, weight i = 1 := by
  unfold weight
  rw [ENNReal.tsum_mul_left,ENNReal.tsum_geometric_two]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

def law (μ : SigmaValuation X) : SigmaValuation (RowOpens X) where
  toFun a := ∑' i, weight i * μ (a i)
  map_bot' := by change ∑' i, weight i * μ ⊥ = 0; simp
  monotone' _ _ le := tsum_le_tsum fun i => mul_le_mul_right (μ.mono (le i)) _
  modular' a b := by
    rw [← tsum_add,← tsum_add]
    exact tsum_congr fun i => by rw [← mul_add,← mul_add,μ.modular]; rfl
  σcontinuous' f hf := by
    let h (i n : ℕ) := weight i * μ (f n i)
    have mono (i) : Monotone (h i) := fun _ _ le => mul_le_mul_right (μ.mono (hf le i)) _
    have eq (i) : weight i * μ (σSup f i) = ⨆ n, h i n := by
      change weight i * μ (σSup (fun n => f n i)) = _
      rw [μ.σcontinuous (show Monotone fun n => f n i from fun _ _ le => hf le i),
        ENNReal.mul_iSup]
    simp_rw [eq,tsum_eq_iSup_sum,ENNReal.finsetSum_iSup_of_monotone mono]
    exact iSup_comm

instance probability (μ : SigmaValuation X) [μ.IsProbabilityValuation] :
    (law μ).IsProbabilityValuation := by
  constructor
  change ∑' i, weight i * μ ⊤ = 1
  rw [ENNReal.tsum_mul_right,sum_weight,one_mul,IsProbabilityValuation.measure_top]

variable {μ : SigmaValuation X} [μ.IsProbabilityValuation] (faith : Random.IsFaithful μ)
include faith

theorem faithful : Random.IsFaithful (law μ) := by
  intro a b le eq
  funext i
  apply faith _ _ (le i)
  apply (μ.mono (le i)).eq_or_lt.resolve_right
  intro lt
  have small (j) := mul_le_mul_right (μ.mono (le j)) (weight j)
  have strict : weight i * μ (a i) < weight i * μ (b i) :=
    ENNReal.mul_lt_mul_right (by simp [weight])
      (ENNReal.mul_ne_top (by simp) (ENNReal.pow_ne_top (by simp))) lt
  exact (ENNReal.tsum_lt_tsum ((law μ).measure_ne_top a) small strict).ne eq

def atRow (n : ℕ) (c : Clopen X) : Clopen (RowOpens X) where
  elt := single n c.elt
  compl := fun i => if i = n then c.compl else ⊤
  isCompl' := by
    apply IsCompl.of_eq <;> funext i
    · change single n c.elt i ⊓ (if i = n then c.compl else ⊤) = ⊥
      by_cases e : i = n <;> simp [single,e,c.isCompl'.inf_eq_bot]
    change single n c.elt i ⊔ (if i = n then c.compl else ⊤) = ⊤
    by_cases e : i = n <;> simp [single,e,c.isCompl'.sup_eq_top]

theorem generated (g : ClopenGenerated X) : ClopenGenerated (RowOpens X) := by
  apply ClopenGenerated.of_separation (faithful faith)
  intro a b le n
  obtain ⟨c,h⟩ := g (a n)
  rw [← h]
  exact σSup_le _ _ fun i => single_le.mp (le (atRow n (c i)) (single_le.mpr
    ((le_σSup (fun j => (c j).elt) i).trans h.le)))

end
end RowOpens

namespace CantorSpace.NullPieces
open NoAlarm

theorem row_copy :
    ∃ e : RandomOpens ≃o RowOpens RandomOpens,
      ∀ u, randomValuation u = RowOpens.law randomValuation (e u) :=
  ClopenCuts.classification randomValuation_faithful
    (RowOpens.faithful randomValuation_faithful)
    (by rw [IsProbabilityValuation.measure_top,IsProbabilityValuation.measure_top])
    no_atoms (no_atom_of_coin_map RowOpens.diagonal) random_basis (RowOpens.basis random_basis)
    random_clopen_cover (RowOpens.generated randomValuation_faithful random_clopen_cover)

end CantorSpace.NullPieces
