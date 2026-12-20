/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.LocalMarking
import LocaleLean.Integration.ClopenThinning
import LocaleLean.Integration.RelativeGDelta
import LocaleLean.Integration.LocalDeadlines
import LocaleLean.Integration.ConditioningHull

/-! # Simultaneous clopen approximations to two singular laws -/

open scoped ENNReal
open SigmaCompleteLattice
noncomputable section
namespace SigmaValuation.FiniteLaw
variable {X : Type*} [SigmaFrame X]
  {μ ν ρ τ : FiniteLaw X} {A B : SigmaSublocale X}
open LocaleLean.Integration
namespace Singular

theorem clopen (s : ν.Singular μ) (base : ClopenGenerated X) (ε : ℝ) (pos : 0 < ε) :
    ∃ C : Clopen X, (μ C.elt).toReal < ε ∧ (ν ⊤).toReal - ε < (ν C.elt).toReal := by
  have fit := Conditioning.fitted_of_clopens base
  by_cases h : (ν ⊤).toReal - ε < 0
  · exact ⟨⊥,by simpa using pos,by simpa using h⟩
  have l := (ENNReal.ofReal_lt_iff_lt_toReal (le_of_not_gt h) (ν.ne_top ⊤)).mpr
    (sub_lt_self _ pos)
  obtain ⟨A,z,k⟩ := s.approx l
  have b : μ.val.outerSub A < ENNReal.ofReal ε := by
    rw [μ.ordinary_iff.mpr (μ.val.approximate_of_fitted fit),z]
    exact ENNReal.ofReal_pos.mpr pos
  obtain ⟨U,d⟩ := iInf_lt_iff.mp b
  obtain ⟨g,e⟩ := iInf_lt_iff.mp d
  have t := k.trans_le ((ν.price_mono g).trans_eq (ν.price_open U))
  obtain ⟨C,m,rfl⟩ := TailLaw.increasing_clopens base U
  have r := ν.val.σcontinuous (show Monotone (fun i => (C i).elt) from fun i j w => m w)
  rw [r,lt_iSup_iff] at t
  obtain ⟨i,a⟩ := t
  exact ⟨C i,ENNReal.toReal_lt_of_lt_ofReal
    ((μ.val.mono (le_σSup (fun j => (C j).elt) i)).trans_lt e),
    (ENNReal.ofReal_lt_iff_lt_toReal (le_of_not_gt h) (ν.ne_top _)).mp a⟩

/-- Arbitrarily late terms cost arbitrarily little for μ. Covering an
unbounded subsequence forces full ν-price. -/
theorem separating_sequence (s : ν.Singular μ) (base : ClopenGenerated X) :
    ∃ C : ℕ → Clopen X, (∀ n, ∀ ε : ℝ, 0 < ε →
      ∃ j ≥ n, (μ (C j).elt).toReal < ε) ∧
      ∀ u : X, (∀ n, ∃ j ≥ n, (C j).elt ≤ u) → ν u = ν ⊤ := by
  choose C a b using fun n : ℕ => s.clopen base ((2⁻¹ : ℝ)^n) (by positivity)
  have small (n : ℕ) (ε : ℝ) (p : 0 < ε) : ∃ j ≥ n, (2⁻¹ : ℝ)^j < ε := by
    obtain ⟨k,l⟩ := exists_pow_lt_of_lt_one p (by norm_num : (2⁻¹ : ℝ) < 1)
    exact ⟨max k n,le_max_right _ _,(pow_le_pow_of_le_one (by norm_num)
      (by norm_num) (le_max_left _ _)).trans_lt l⟩
  refine ⟨C,fun n ε p => ?_,fun u k => ?_⟩
  · obtain ⟨j,r,h⟩ := small n ε p
    exact ⟨j,r,(a j).trans h⟩
  apply (ENNReal.toReal_eq_toReal_iff' (ν.ne_top u) (ν.ne_top ⊤)).mp
  refine le_antisymm (ENNReal.toReal_mono (ν.ne_top _) (ν.val.mono le_top))
    (le_of_not_gt fun d => ?_)
  obtain ⟨n,_,t⟩ := small 0 _ (sub_pos.mpr d)
  obtain ⟨j,w,l⟩ := k n
  have q := (pow_le_pow_of_le_one (by norm_num) (by norm_num) w).trans_lt t
  have g := (b j).trans_le (ENNReal.toReal_mono (ν.ne_top u) (ν.val.mono l))
  linarith

end Singular
end SigmaValuation.FiniteLaw
end
