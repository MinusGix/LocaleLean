/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/

import LocaleLean.Integration.FrequencyLaw
import LocaleLean.Integration.UnboundedSections

/-! # A closed survivor with full relative support for every nondegenerate coin

The forbidden blocks are exactly the rare all-tails blocks in the
unbounded-section game. They can overlap. Once a prefix is fixed,
one head seals it off from all future blocks. A geometric tail estimate
then leaves a positive probability of survival under each coin.
-/

open MeasureTheory Filter TopologicalSpace SigmaCompleteLattice SigmaValuation
open scoped ENNReal
namespace CantorSpace.RareBlocks
open Frequency LocaleLean.Integration.TailLaw
noncomputable section

/-- Some forbidden block starts at k or later. -/
def alarmAfter (k : ℕ) : Coins := after (fun n => (block n).elt) k

theorem mem_alarmAfter {x : ℕ → Bool} {k : ℕ} :
    x ∈ alarmAfter k ↔ ∃ n ≥ k, x ∈ (block n).elt := by
  rw [alarmAfter, mem_after]
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨i + k, Nat.le_add_left _ _, hi⟩
  · rintro ⟨n, h, hn⟩
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le h
    exact ⟨i, by rwa [add_comm]⟩

theorem dense_alarmAfter (k : ℕ) : IsDense (SigmaSublocale.openSub (alarmAfter k)) := by
  intro U h
  change ⊥ ⊓ alarmAfter k = U ⊓ alarmAfter k at h
  rw [bot_inf_eq] at h
  apply bot_unique
  intro x hx
  obtain ⟨s, u, hu, hs⟩ := isOpen_pi_iff.mp U.isOpen _ hx
  let n := s.sup id + k + 1
  let y := fun i => if i < n then x i else false
  have hy : y ∈ U := by
    apply hs
    intro i hi
    have a : i ≤ s.sup id := Finset.le_sup (f := id) hi
    rw [show y i = x i from ite_eq_left (by unfold n; omega)]
    exact (hu i hi).2
  have hb : y ∈ (block n).elt := by
    rw [block, mem_cylinder]
    intro i hi
    exact ite_eq_right (Nat.not_lt.mpr (Finset.mem_Ico.mp hi).1)
  have bad : y ∈ U ⊓ alarmAfter k := ⟨hy, mem_alarmAfter.mpr ⟨n, by unfold n; omega, hb⟩⟩
  rw [← h] at bad
  exact False.elim bad

variable (m : Measure Bool) [IsProbabilityMeasure m]

theorem cylinder_mass (s : Finset ℕ) (w : ℕ → Bool) :
    law m (cylinder s w).elt = ∏ i ∈ s, m {w i} := by
  change streams m (Set.pi (s : Set ℕ) (fun i => {w i})) = _
  rw [streams, Measure.infinitePi_pi _ (by intros; measurability)]

private theorem late_cost (w : ℕ → Bool) {N n : ℕ} (h : N ≤ n) :
    law m ((cylinder (Finset.range N) w).elt ⊓ (block n).elt) ≤
      law m (cylinder (Finset.range N) w).elt * m {false} ^ n := by
  let s := Finset.range N
  let t := Finset.Ico n (n + (n + 1 + (n + 1)))
  let y := fun i => if i < N then w i else false
  have ts (i) (hi : i ∈ t) : ¬ i < N := Nat.not_lt.mpr (h.trans (Finset.mem_Ico.mp hi).1)
  have dis : Disjoint s t := Finset.disjoint_left.mpr fun i a b => ts i b (Finset.mem_range.mp a)
  have sub : (cylinder s w).elt ⊓ (block n).elt ≤ (cylinder (s ∪ t) y).elt := by
    rintro x ⟨a, b⟩
    rw [mem_cylinder]
    intro i hi
    rcases Finset.mem_union.mp hi with h' | h'
    · exact ((mem_cylinder _ _ _).mp a i h').trans (ite_eq_left (Finset.mem_range.mp h')).symm
    · exact ((mem_cylinder _ _ _).mp b i h').trans (ite_eq_right (ts i h')).symm
  apply le_trans ((law m).mono sub)
  rw [cylinder_mass, cylinder_mass, Finset.prod_union dis]
  have a : (∏ i ∈ s, m {y i}) = ∏ i ∈ s, m {w i} :=
    Finset.prod_congr rfl fun i hi => by
      rw [show y i = w i from ite_eq_left (Finset.mem_range.mp hi)]
  have b : (∏ i ∈ t, m {y i}) = ∏ _i ∈ t, m {false} :=
    Finset.prod_congr rfl fun i hi => by rw [show y i = false from ite_eq_right (ts i hi)]
  rw [a, b, Finset.prod_const]
  exact mul_le_mul_right (pow_le_pow_of_le_one zero_le prob_le_one
    (by unfold t; rw [Nat.card_Ico]; omega)) _

private theorem cheap_tail (supp : ∀ b, m {b} ≠ 0) :
    ∀ᶠ N : ℕ in atTop, (∑' i : ℕ, m {false} ^ (i + N)) < 1 := by
  have lt : m {false} < 1 := by
    rw [show ({false} : Set Bool) = {true}ᶜ by ext b; cases b <;> simp,
      measure_compl (measurableSet_singleton true) (measure_ne_top _ _), measure_univ]
    exact ENNReal.sub_lt_self (by simp) one_ne_zero (supp _)
  have fin : (∑' i : ℕ, m {false} ^ i) ≠ ⊤ := by
    rw [ENNReal.tsum_geometric, ENNReal.inv_ne_top]
    exact (tsub_pos_of_lt lt).ne'
  exact (ENNReal.tendsto_sum_nat_add (fun i => m {false} ^ i) fin).eventually
    (gt_mem_nhds zero_lt_one)

/-- Any open meeting the survivor contains a positive cylinder on which
the alarm costs strictly less than the whole cylinder. -/
theorem survivor_support (supp : ∀ b, m {b} ≠ 0) (k : ℕ) (U : Coins)
    (hu : ¬ U ≤ alarmAfter k) : ∃ C ≤ U, law m (C ⊓ alarmAfter k) < law m C := by
  obtain ⟨x, hx, good⟩ := Set.not_subset.mp hu
  obtain ⟨s, u, hs, sub⟩ := isOpen_pi_iff.mp U.isOpen _ hx
  obtain ⟨N, cheap, large⟩ := ((cheap_tail m supp).and (eventually_gt_atTop (s.sup id + 1))).exists
  let w := fun i => if i < N - 1 then x i else true
  let C := (cylinder (Finset.range N) w).elt
  have cu : C ≤ U := by
    intro y hy
    apply sub
    intro i hi
    have a : i ≤ s.sup id := Finset.le_sup (f := id) hi
    rw [(mem_cylinder _ _ _).mp hy i (Finset.mem_range.mpr (by omega)),
      show w i = x i from ite_eq_left (by omega)]
    exact (hs i hi).2
  have miss : C ⊓ alarmAfter k ≤ alarmAfter N ⊓ C := by
    rintro y ⟨hy, a⟩
    obtain ⟨n, hnk, hn⟩ := mem_alarmAfter.mp a
    refine ⟨mem_alarmAfter.mpr ⟨n, ?_, hn⟩, hy⟩
    by_contra! early
    rw [block, mem_cylinder] at hn
    by_cases last : N - 1 < n + (n + 1 + (n + 1))
    · have e := hn (N-1) (Finset.mem_Ico.mpr ⟨by omega, last⟩)
      rw [(mem_cylinder _ _ _).mp hy _ (Finset.mem_range.mpr (by omega)),
        show w (N-1) = true from ite_eq_right (lt_irrefl _)] at e
      contradiction
    apply good
    refine mem_alarmAfter.mpr ⟨n, hnk, ?_⟩
    rw [block, mem_cylinder]
    intro i hi
    have hi' := (Finset.mem_Ico.mp hi).2
    have e := hn i hi
    rw [(mem_cylinder _ _ _).mp hy _ (Finset.mem_range.mpr (by omega)),
      show w i = x i from ite_eq_left (by omega)] at e
    exact e
  have ne : law m C ≠ 0 := by
    unfold C
    rw [cylinder_mass]
    exact Finset.prod_ne_zero_iff.mpr fun _ _ => supp _
  refine ⟨C, cu, lt_of_le_of_lt ((law m).mono miss) ?_⟩
  rw [alarmAfter, after, SigmaFrame.σSup_inf_eq]
  calc
    _ ≤ _ := countable_subadditive _ (law m)
    _ ≤ ∑' i, law m C * m {false} ^ (i + N) := by
      apply tsum_le_tsum
      intro i
      dsimp only
      rw [inf_comm]
      exact late_cost m w (Nat.le_add_left N i)
    _ = law m C * ∑' i, m {false} ^ (i + N) := ENNReal.tsum_mul_left
    _ < law m C * 1 := (ENNReal.mul_lt_mul_iff_right ne ((law m).measure_ne_top _)).mpr cheap
    _ = _ := mul_one _

end
end CantorSpace.RareBlocks
