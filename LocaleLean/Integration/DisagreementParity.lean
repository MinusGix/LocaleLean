/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/

import LocaleLean.Integration.FairMatching

/-! # A new decidable bet with oscillating conditional prices

When the first disagreement has to occur, its parity is decidable.
Conditioning on longer and longer agreement gives the alternating
prices 1/3 and 2/3. Every old clopen has a convergent price, so this
clopen has no clopen representative on the product before joint Ran.
-/

open SigmaFrame SigmaFrame.Tensor SigmaCompleteLattice SigmaValuation
open scoped LocaleIntegral ENNReal Topology
namespace CantorSpace.Joint
open LocaleLean.Integration AtZero Filter
open SigmaSublocale (openSub closedSub)
noncomputable section

private def evens : Set ℕ := {i | i % 2 = 0}

/-- Tosses are numbered starting at one. -/
def evenDisagreement : Clopen JointOpens where
  elt := firstDisagreement evens
  compl := firstDisagreement evensᶜ
  isCompl' := IsCompl.of_eq
    (by rw [← firstDisagreement.map_inf, inf_compl_eq_bot, firstDisagreement.map_bot])
    (by rw [← firstDisagreement.map_sup, sup_compl_eq_top, firstDisagreement.map_top])

theorem tail_eq (n : ℕ) : firstDisagreement (Set.Ioi n) = project (matching n) :=
  Search.firstAnswer_tail mismatch mismatch_cover mismatch_mono n

private def total (n : ℕ) := (jointLaw (project (matching n))).toReal

private def part (n : ℕ) (W : JointOpens) :=
  (jointLaw (project (matching n) ⊓ W)).toReal

private theorem split (n : ℕ) :
    total n = part n evenDisagreement.elt + part n evenDisagreement.compl := by
  let V := project (matching n)
  have eq := jointLaw.map_sup_of_Disjoint (evenDisagreement.isCompl'.disjoint.mono
    (inf_le_right (a := V)) (inf_le_right (a := V)))
  rw [← SigmaFrame.inf_sup_left, evenDisagreement.isCompl'.sup_eq_top, inf_top_eq] at eq
  exact (congrArg ENNReal.toReal eq).trans
    (ENNReal.toReal_add (jointLaw.measure_ne_top _) (jointLaw.measure_ne_top _))

private theorem even_step (n : ℕ) :
    part (2 * n) evenDisagreement.elt = part (2 * n + 1) evenDisagreement.elt := by
  have e : Set.Ioi (2 * n) ⊓ evens = Set.Ioi (2 * n + 1) ⊓ evens := by
    ext i
    change (2 * n < i ∧ i % 2 = 0) ↔ 2 * n + 1 < i ∧ i % 2 = 0
    omega
  unfold part
  change (jointLaw (_ ⊓ firstDisagreement evens)).toReal =
    (jointLaw (_ ⊓ firstDisagreement evens)).toReal
  rw [← tail_eq, ← tail_eq, ← firstDisagreement.map_inf, ← firstDisagreement.map_inf, e]

private theorem odd_step (n : ℕ) :
    part (2 * n + 1) evenDisagreement.compl = part (2 * n + 2) evenDisagreement.compl := by
  have e : Set.Ioi (2 * n + 1) ⊓ evensᶜ = Set.Ioi (2 * n + 2) ⊓ evensᶜ := by
    ext i
    change (2 * n + 1 < i ∧ ¬ i % 2 = 0) ↔ 2 * n + 2 < i ∧ ¬ i % 2 = 0
    omega
  unfold part
  change (jointLaw (_ ⊓ firstDisagreement evensᶜ)).toReal =
    (jointLaw (_ ⊓ firstDisagreement evensᶜ)).toReal
  rw [← tail_eq, ← tail_eq, ← firstDisagreement.map_inf, ← firstDisagreement.map_inf, e]

private theorem total_value (n : ℕ) : total n = (2⁻¹ : ℝ) ^ n := by
  unfold total
  rw [← tail_eq, firstDisagreement_tail, ENNReal.toReal_pow, ENNReal.toReal_inv]
  norm_num

private theorem half_step (n : ℕ) : total (n + 1) = total n / 2 := by
  rw [total_value, total_value, pow_succ]
  ring

private theorem even_at (n : ℕ) : part (2 * n) evenDisagreement.elt = total (2 * n) / 3 := by
  let gap (i : ℕ) := part (2 * i) evenDisagreement.elt - total (2 * i) / 3
  have const (i : ℕ) : gap i = gap 0 := by
    induction i with
    | zero => rfl
    | succ i ih =>
      refine Eq.trans ?_ ih
      unfold gap
      rw [Nat.mul_succ]
      linarith only [even_step i, odd_step i, split (2 * i + 1), split (2 * i + 2),
        half_step (2 * i), half_step (2 * i + 1)]
  have lim : Tendsto (fun i : ℕ => total (2 * i)) atTop (𝓝 0) := by
    simp_rw [total_value, pow_mul]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have tiny : Tendsto (fun i : ℕ => part (2 * i) evenDisagreement.elt) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim
      (fun _ => ENNReal.toReal_nonneg)
      (fun _ => ENNReal.toReal_mono (jointLaw.measure_ne_top _) (jointLaw.mono inf_le_left))
  have vanishes : Tendsto gap atTop (𝓝 0) := by
    simpa [gap] using tiny.sub (lim.div_const 3)
  have e : gap 0 = 0 := tendsto_nhds_unique
    (tendsto_const_nhds.congr' (Eventually.of_forall fun i => (const i).symm)) vanishes
  exact sub_eq_zero.mp ((const n).trans e)

/-- Price given n matching tosses. -/
def parityPrice (n : ℕ) := price jointLaw evenDisagreement.elt (project (matching n))

theorem parity_prices (n : ℕ) :
    parityPrice (2 * n) = 1 / 3 ∧ parityPrice (2 * n + 1) = 2 / 3 := by
  have hp (i : ℕ) : 0 < total i := matching_pos i
  have form (i : ℕ) : parityPrice i = part i evenDisagreement.elt / total i := rfl
  rw [form, form, div_eq_iff (hp _).ne', div_eq_iff (hp _).ne', ← even_step,
    even_at, half_step]
  constructor <;> ring

theorem parity_no_limit (r : ℝ) : ¬ Tendsto parityPrice atTop (𝓝 r) := by
  intro lim
  have a : Tendsto (fun n : ℕ => 2 * n) atTop atTop :=
    tendsto_atTop_mono (f := id) (fun n => by dsimp; omega) tendsto_id
  have b : Tendsto (fun n : ℕ => 2 * n + 1) atTop atTop :=
    tendsto_atTop_mono (f := id) (fun n => by dsimp; omega) tendsto_id
  have e : r = 1 / 3 := tendsto_nhds_unique (lim.comp a)
    (tendsto_const_nhds.congr' (Eventually.of_forall fun i => (parity_prices i).1.symm))
  have f : r = 2 / 3 := tendsto_nhds_unique (lim.comp b)
    (tendsto_const_nhds.congr' (Eventually.of_forall fun i => (parity_prices i).2.symm))
  linarith

theorem parity_is_new :
    ¬ ∃ A : Clopen Square, project A.elt = evenDisagreement.elt := by
  rintro ⟨A, e⟩
  have h := projected_limit A
  rw [e] at h
  exact parity_no_limit _ h

end
end CantorSpace.Joint
