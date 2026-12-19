/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/

import LocaleLean.Integration.SequentialLimits

/-! # Matching finite price lists and matching all clopens

An arbitrary finitely additive price agrees on each finite list with
a genuine law when the space has a finite full-support valuation.
Agreement in the limit along one sequence on every clopen is much
stronger. We also package a conditional price as a probability law.
-/

open scoped ENNReal Topology
namespace LocaleLean.Integration.AtZero
open SigmaValuation Filter
noncomputable section
variable {X : Type*} [SigmaFrame X] (μ : SigmaValuation X) [IsFiniteValuation μ]

/-- A scalar multiple of a valuation. -/
private def weighted (ν : SigmaValuation X) (w : ℝ≥0∞) : SigmaValuation X where
  toFun A := ν A * w
  map_bot' := by simp
  monotone' _ _ h := mul_le_mul_left (ν.mono h) _
  modular' A C := by rw [← add_mul, ← add_mul, SigmaValuation.modular]
  σcontinuous' f hf := by rw [SigmaValuation.σcontinuous _ hf, ENNReal.iSup_mul]

/-- Normalized restriction as a law on the ambient opens. -/
def onReport (B : X) : SigmaValuation X := weighted (μ.restrict B) (μ B)⁻¹

theorem onReport_top {B : X} (ne : μ B ≠ 0) : onReport μ B ⊤ = 1 := by
  change μ (B ⊓ ⊤) * _ = _
  rw [inf_top_eq, ENNReal.mul_inv_cancel ne (μ.measure_ne_top _)]

omit [IsFiniteValuation μ] in
theorem onReport_price (A B : X) : (onReport μ B A).toReal = price μ A B := by
  change (μ (B ⊓ A) * (μ B)⁻¹).toReal = _
  rw [ENNReal.toReal_mul, ENNReal.toReal_inv, price, div_eq_mul_inv]

theorem onReport_prob {B : X} (h : 0 < (μ B).toReal) : IsProbabilityValuation (onReport μ B) :=
  ⟨onReport_top μ fun e => by simp [e] at h⟩

/-- A single sequence cannot imitate a merely finitely additive price
on every clopen. -/
theorem all_clopens_iff (gen : ClopenGenerated X) {V : ℕ → X}
    (pos : ∀ n, 0 < (μ (V n)).toReal) :
    (∀ C : Clopen X, ∃ b, Tendsto (fun n => price μ C.elt (V n)) atTop (𝓝 b)) ↔
      ∃ ν : SigmaValuation X, IsProbabilityValuation ν ∧ ClopenLimit μ ν V := by
  constructor
  · intro h
    choose r lim using h
    have : ∀ n, IsProbabilityValuation (onReport μ (V n)) := fun n => onReport_prob μ (pos n)
    obtain ⟨ν, ⟨prob, pay⟩, _⟩ := ClopenPrice.sequential_limit
      (fun n => onReport μ (V n)) gen (r := r) (fun C => by simp_rw [onReport_price]; exact lim C)
    exact ⟨ν, prob, fun C => by rw [pay]; exact lim C⟩
  rintro ⟨ν, _, lim⟩ C
  exact ⟨_, lim C⟩

end
end LocaleLean.Integration.AtZero

namespace LocaleLean.Integration.ClopenPrice
open SigmaValuation Filter AtZero
noncomputable section
variable {X : Type*} [SigmaFrame X]

variable (μ : SigmaValuation X) [IsFiniteValuation μ] (supp : ∀ W, μ W = 0 → W = ⊥)
  (p : ClopenPrice X)

include supp in
private theorem match_under (s : Finset (Clopen X)) (W : Clopen X) :
    ∃ ν : SigmaValuation X, ν ⊤ = p.pay W ∧ (∀ A, ν A = ν (W.elt ⊓ A)) ∧
      ∀ A ∈ s, ν A.elt = p.pay (W ⊓ A) := by
  classical
  induction s using Finset.induction_on generalizing W with
  | empty =>
    let ν := weighted (onReport μ W.elt) (p.pay W)
    refine ⟨ν, ?_, fun A => ?_, by simp⟩
    · change onReport μ W.elt ⊤ * p.pay W = _
      by_cases z : μ W.elt = 0
      · rw [Clopen.ext (supp _ z) (Z := ⊥), p.zero, mul_zero]
      rw [onReport_top μ z, one_mul]
    · change μ (W.elt ⊓ A) * _ * _ = μ (W.elt ⊓ (W.elt ⊓ A)) * _ * _
      rw [← inf_assoc, inf_idem]
  | @insert B s _ ih =>
    obtain ⟨ν, v, sv, hv⟩ := ih (W ⊓ B)
    obtain ⟨ρ, r, sr, hr⟩ := ih (W ⊓ Bᶜ)
    refine ⟨Random.sumLaw ν ρ, (congrArg₂ (· + ·) v r).trans (p.split W B), ?_, ?_⟩
    · intro A
      change ν A + ρ A = ν (W.elt ⊓ A) + ρ (W.elt ⊓ A)
      rw [sv A, sr A, sv (W.elt ⊓ A), sr (W.elt ⊓ A), ← inf_assoc, ← inf_assoc,
        inf_eq_left.mpr (show (W ⊓ B).elt ≤ W.elt from inf_le_left),
        inf_eq_left.mpr (show (W ⊓ Bᶜ).elt ≤ W.elt from inf_le_left)]
    intro A ha
    change ν A.elt + ρ A.elt = _
    rcases Finset.mem_insert.mp ha with rfl | h
    · rw [sv, inf_eq_left.mpr (show (W ⊓ A).elt ≤ A.elt from inf_le_right),
        sr, (A.isCompl'.symm.disjoint.mono_left
          (show (W ⊓ Aᶜ).elt ≤ A.compl from inf_le_right)).eq_bot, ρ.map_bot, add_zero]
      simpa only [inf_top_eq] using (sv ⊤).symm.trans v
    rw [hv A h, hr A h, inf_right_comm W B A, inf_right_comm W Bᶜ A, p.split]

include supp in
/-- Finitely many clopen prices always agree with a genuine law, even
if the proposed prices admit a countable discount on certainty. -/
theorem finite_match (s : Finset (Clopen X)) :
    ∃ ν : SigmaValuation X, IsProbabilityValuation ν ∧ ∀ A ∈ s, ν A.elt = p.pay A := by
  obtain ⟨ν, e, _, h⟩ := match_under μ supp p s ⊤
  exact ⟨ν, ⟨e.trans p.one⟩, fun A ha => by simpa only [top_inf_eq] using h A ha⟩

end
end LocaleLean.Integration.ClopenPrice
