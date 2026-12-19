/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/

import LocaleLean.Integration.ExactLaws

/-! # A discrete report and the tail formula for its mean

An increasing clopen cover is equivalent to knowing when its first
success has happened. The usual expectation formula uses only countable
additivity of a σ-valuation. No points are needed.
-/

open scoped ENNReal
namespace LocaleLean.Integration.Search
open SigmaCompleteLattice SigmaValuation
noncomputable section
variable {X : Type*} [SigmaFrame X]

theorem firstAnswer_by (C : ℕ → Clopen X) (cover : σSup (fun n => (C n).elt) = ⊤)
    (mono : Monotone fun n => (C n).elt) (n : ℕ) :
    firstAnswer C cover (Set.Iic n) = (C n).elt := by
  change result (first C) _ = _
  apply le_antisymm
  · exact result_le.mpr fun i hi => inf_le_left.trans (mono hi)
  calc
    (C n).elt = σSup (first C) ⊓ (C n).elt := by rw [first_cover C cover, top_inf_eq]
    _ ≤ _ := by
      rw [SigmaFrame.σSup_inf_eq]
      apply σSup_le
      intro i
      by_cases h : i ≤ n
      · exact inf_le_left.trans (le_result h)
      have le : (C n).elt ≤ (seen C i).elt := by
        rw [seen_eq]
        exact le_partialSup (fun k => (C k).elt) (lt_of_not_ge h)
      exact ((seen C i).isCompl'.symm.disjoint.mono inf_le_right le).le_bot.trans bot_le

theorem firstAnswer_tail (C : ℕ → Clopen X) (cover : σSup (fun n => (C n).elt) = ⊤)
    (mono : Monotone fun n => (C n).elt) (n : ℕ) :
    firstAnswer C cover (Set.Ioi n) = (C n).compl := by
  let a := firstAnswer C cover
  have c : IsCompl (a (Set.Iic n)) (a (Set.Ioi n)) := by
    rw [← Set.compl_Iic]
    exact IsCompl.of_eq (by rw [← a.map_inf, inf_compl_eq_bot, a.map_bot])
      (by rw [← a.map_sup, sup_compl_eq_top, a.map_top])
  have e := firstAnswer_by C cover mono n
  change a _ = _ at e
  rw [e] at c
  exact c.right_unique (C n).isCompl'

/-- Expected output, allowing infinity and arbitrary total mass. -/
def mean (μ : SigmaValuation X) (a : Set ℕ →σ X) : ℝ≥0∞ :=
  ∑' n : ℕ, (n : ℝ≥0∞) * μ (a {n})

theorem mean_eq_sum_tails (μ : SigmaValuation X) (a : Set ℕ →σ X) :
    mean μ a = ∑' n : ℕ, μ (a (Set.Ioi n)) := by
  have sum (n) :
      μ (a (Set.Ioi n)) = ∑' i : ℕ, if n < i then μ (a {i}) else 0 := by
    let f := fun i : ℕ => if n < i then ({i} : Set ℕ) else ⊥
    have eq : Set.Ioi n = σSup f := by
      ext j
      change n < j ↔ j ∈ ⋃ i, f i
      rw [Set.mem_iUnion]
      refine ⟨fun h => ⟨j, by simp [f, h]⟩, ?_⟩
      rintro ⟨i, hi⟩
      unfold f at hi
      split at hi
      next q => exact (Set.mem_singleton_iff.mp hi).symm ▸ q
      · exact False.elim hi
    have sub (i) : f i ≤ {i} := by unfold f; split <;> simp
    have d (i j) (h : i ≠ j) : Disjoint (a (f i)) (a (f j)) := by
      have q := (Set.disjoint_singleton.mpr h).mono (sub i) (sub j)
      rw [disjoint_iff, ← a.map_inf, q.eq_bot, a.map_bot]
    rw [eq, a.map_σSup, μ.countably_additive d]
    apply tsum_congr
    intro i
    unfold f
    split
    · rfl
    · rw [a.map_bot, μ.map_bot]
  simp_rw [sum]
  rw [tsum_comm]
  apply tsum_congr
  intro i
  rw [tsum_eq_sum (s := Finset.range i) (fun n hn => ite_eq_right
    (fun h => hn (Finset.mem_range.mpr h)))]
  rw [Finset.sum_congr rfl (g := fun _ => μ (a {i}))
    (fun n hn => ite_eq_left (Finset.mem_range.mp hn)), Finset.sum_const,
    Finset.card_range, nsmul_eq_mul]

end
end LocaleLean.Integration.Search
