/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/

import LocaleLean.Integration.SurvivingBlocks
import LocaleLean.Integration.SingularCoins
import LocaleLean.SigmaSublocale.QuotientEquiv

/-! # The common random part is strictly larger than the smallest dense part

All nondegenerate i.i.d. coins share countably many pairwise disjoint,
nonempty sublocales outside the smallest dense part of Cantor space.
Each one specifies the exact last starting position of a rare block.
-/

open SigmaSublocale SigmaValuation
namespace Random
variable {X : Type*} [SigmaFrame X] (μ : SigmaValuation X) [IsFiniteValuation μ]
  (fit : IsFitted X)

include fit in
/-- If the restriction to a closed sublocale has full relative support,
its smallest dense part lies in Ran. -/
theorem dense_closed_le_ran (U : X)
    (h : ∀ W, ¬ W ≤ U → ∃ C ≤ W, μ (C ⊓ U) < μ C) :
    comap (closedSub U) densestSub ≤ ran μ := by
  let π := SigmaSublocale.Quotient.mkHom (closedSub U)
  rw [isFitted_le_iff fit]
  intro V hv
  have full := (ran_le_openSub_iff μ fit V).mp hv
  have cancel (W : X) (e : W ⊓ V ≤ U) : W ≤ U := by
    by_contra bad
    obtain ⟨C, le, cheap⟩ := h W bad
    have t : μ (V ⊔ C) = μ ⊤ :=
      le_antisymm (μ.le_map_top _) (full.ge.trans (μ.mono le_sup_left))
    have c := μ.modular V C
    rw [t, full, inf_comm V] at c
    have eq := WithTop.add_left_cancel (μ.measure_ne_top _) c
    exact cheap.not_ge (eq.le.trans (μ.mono (le_inf inf_le_left
      ((inf_le_inf_right _ le).trans e))))
  have dense : IsDense (openSub (π V)) := by
    intro A
    induction A using SigmaSublocale.Quotient.inductionOn
    rename_i W
    change ⊥ ⊓ π V = π W ⊓ π V → π W = ⊥
    rw [bot_inf_eq, ← π.map_inf, ← π.map_bot]
    intro a
    have q := SigmaSublocale.Quotient.mk_eq_mk.mp a
    change ⊥ ⊔ U = W ⊓ V ⊔ U at q
    rw [bot_sup_eq] at q
    apply SigmaSublocale.Quotient.mk_eq_mk.mpr
    change W ⊔ U = ⊥ ⊔ U
    rw [bot_sup_eq, sup_eq_right.mpr (cancel W (sup_eq_right.mp q.symm))]
  intro A B e
  refine le_densestSub dense (π A) (π B) ?_
  change π A ⊓ π V = π B ⊓ π V
  rw [← π.map_inf, ← π.map_inf]
  exact congrArg π e

end Random

namespace CantorSpace.RareBlocks
open Frequency MeasureTheory
open scoped unitInterval
noncomputable section

/-- The smallest dense part of the closed condition of no more blocks
from time k onwards. -/
def survivor (k : ℕ) : SigmaSublocale Coins :=
  comap (closedSub (alarmAfter k)) densestSub

/-- Last forbidden block starts at exactly k. -/
def lastBlock (k : ℕ) : SigmaSublocale Coins :=
  openSub (block k).elt ⊓ survivor (k + 1)

theorem lastBlock_possible (k : ℕ) : lastBlock k ≠ ⊥ := by
  intro eq
  have b : (lastBlock k).rel ⊥ ⊤ := by rw [eq]; trivial
  rw [lastBlock, openSub_inf_rel, bot_inf_eq, top_inf_eq] at b
  have h := SigmaSublocale.Quotient.mk_eq_mk.mp (densestSub_isDense.eq_bot b)
  change (block k).elt ⊔ alarmAfter (k + 1) = ⊥ ⊔ alarmAfter (k + 1) at h
  rw [bot_sup_eq] at h
  let x := fun i : ℕ => decide (k + (k + 1 + (k + 1)) ≤ i)
  have hit : x ∈ (block k).elt := by
    rw [block, mem_cylinder]
    intro i hi
    exact decide_eq_false (Nat.not_le.mpr (Finset.mem_Ico.mp hi).2)
  obtain ⟨n, hn, a⟩ := mem_alarmAfter.mp (sup_eq_right.mp h hit)
  rw [block, mem_cylinder] at a
  have e := a (n + n + n + 1) (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
  simp [x, show k + (k + 1 + (k + 1)) ≤ n + n + n + 1 by omega] at e

theorem lastBlock_in_ran (m : Measure Bool) [IsProbabilityMeasure m]
    (hm : ∀ b, m {b} ≠ 0) (k : ℕ) : lastBlock k ≤ Random.ran (law m) :=
  inf_le_right.trans (Random.dense_closed_le_ran (law m) opens_isFitted _
    (survivor_support m hm (k + 1)))

theorem lastBlock_misses_alarm (k : ℕ) :
    openSub (alarmAfter (k + 1)) ⊓ lastBlock k = ⊥ :=
  bot_unique ((inf_le_inf_left _ (inf_le_right.trans (comap_le _ _))).trans
    (openSub_inf_closedSub_eq_bot _).le)

theorem lastBlock_disjoint (k : ℕ) : densestSub ⊓ lastBlock k = ⊥ :=
  bot_unique ((inf_le_inf_right _ (le_densestSub (dense_alarmAfter (k+1)))).trans
    (lastBlock_misses_alarm k).le)

theorem different_lastBlock {k j : ℕ} (lt : k < j) : lastBlock j ⊓ lastBlock k = ⊥ := by
  have h : (block j).elt ≤ alarmAfter (k+1) :=
    fun _ hx => mem_alarmAfter.mpr ⟨j, lt, hx⟩
  exact bot_unique ((inf_le_inf_right _ (inf_le_left.trans (openSub_mono h))).trans
    (lastBlock_misses_alarm k).le)

/-- The intersection of the random locales for all interior biases. -/
def common : SigmaSublocale Coins := SigmaSublocale.sInf
  {R | ∃ (m : Measure Bool) (_ : IsProbabilityMeasure m), (∀ b, m {b} ≠ 0) ∧ R = Random.ran (law m)}

theorem common_le (m : Measure Bool) [hp : IsProbabilityMeasure m] (hm : ∀ b, m {b} ≠ 0) :
    common ≤ Random.ran (law m) :=
  SigmaSublocale.sInf_le ⟨m, hp, hm, rfl⟩

theorem lastBlock_le_common (k : ℕ) : lastBlock k ≤ common := by
  apply SigmaSublocale.le_sInf
  rintro _ ⟨m, hp, hm, rfl⟩
  exact lastBlock_in_ran m hm k

theorem strictly_larger : densestSub < common := by
  apply lt_of_le_of_ne
  · apply SigmaSublocale.le_sInf
    rintro _ ⟨m, hp, hm, rfl⟩
    exact le_densestSub (ran_coin_dense m hm)
  intro e
  have h := lastBlock_disjoint 0
  rw [e, inf_eq_right.mpr (lastBlock_le_common _)] at h
  exact lastBlock_possible 0 h

theorem common_null (m : Measure Bool) [IsProbabilityMeasure m] :
    (law m).outerSub common = 0 := by
  obtain ⟨p, lo, hi, diff⟩ : ∃ p : I, 0 < (p : ℝ) ∧ (p : ℝ) < 1 ∧ bias m ≠ (p : ℝ) := by
    by_cases a : bias m = 1/2
    · exact ⟨⟨1/3, by constructor <;> norm_num⟩, by norm_num, by norm_num, by norm_num [a]⟩
    · exact ⟨⟨1/2, by constructor <;> norm_num⟩, by norm_num, by norm_num, a⟩
  have h := other_ran_null m (coin p) (by rw [coin_bias]; exact diff)
  exact le_zero_iff.mp (((law m).outerSub_mono (common_le _ (coin_support _ lo hi))).trans h.le)

theorem common_no_law :
    ¬ ∃ ν : SigmaValuation common.Quotient, IsProbabilityValuation ν :=
  (Random.null_inside_ran_iff_no_probability _ opens_isFitted common
    (common_le fairCoin (by intro b; rw [fairCoin_singleton]; simp))).mp (common_null _)

theorem common_frequency (p : I) (lo : 0 < (p : ℝ)) (hi : (p : ℝ) < 1)
    {ε : ℝ} (he : 0 < ε) :
    common ≤ LocaleLean.Integration.TailLaw.infinitelyOften (near p ε) := by
  have h := ran_near (coin p) he
  rw [coin_bias] at h
  exact (common_le _ (coin_support _ lo hi)).trans h

end
end CantorSpace.RareBlocks
