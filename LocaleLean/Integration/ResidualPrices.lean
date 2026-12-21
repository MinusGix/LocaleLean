/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.ResidualParameters

/-! # Unrestricted prices for a fixed compatible family

The construction of a positive finite increment needs exactly a
probability on the interval below the part of the test in the
remainder. For the converse, splitting is guaranteed as soon as
the σ-ideals of opens are principal.
-/

open scoped ENNReal
open SigmaCompleteLattice
noncomputable section
namespace SigmaValuation
open SigmaSublocale (openSub closedSub openSub_inf openSub_mono openSub_bot openSub_top)
open FiniteLaw
variable {X : Type*} [SigmaFrame X] {μ : SigmaValuation X}
variable {A B : SigmaSublocale X}

namespace PatchFamily
variable (F G : PatchFamily μ)

theorem glue_le_iff (p q : Residual μ) :
    (∀ A, (F.glue p).val A ≤ (G.glue q).val A) ↔
      (∀ u A, F.law u A ≤ G.law u A) ∧ (∀ B, p.val B ≤ q.val B) := by
  constructor
  · intro l
    refine ⟨fun u A => ?_,fun B => ?_⟩
    · rw [← F.glue_matches p u A,← G.glue_matches q u A]
      exact l _
    rw [← F.glue_residual p,← G.glue_residual q]
    exact l _
  rintro ⟨k,h⟩ A
  rw [glue_apply,glue_apply,sum_apply,sum_apply]
  exact add_le_add (iSup_mono fun i => k i _) (h _)

/-- Attain an arbitrary increment over the minimum by adding a
valuation supported in the remainder. No extension of that valuation
across the boundary of the interval has to preserve finite prices. -/
theorem increment_price (m : μ.FiniteCompatible A)
    (p : IntervalProbability (A ⊓ μ.remainder)) (r : ℝ≥0∞) :
    ∃ ρ : Extensions μ, F.Matches ρ ∧ ρ.val A = F.sum A + r := by
  obtain ⟨θ,k⟩ := p
  let ν := ((pad θ).slice μ.remainder_distributes).times r
  have z (B) (l : B ∈ μ.covered) : ν B = 0 := by
    rw [show ν B = r * pad θ (B ⊓ μ.remainder) from rfl,
      (covered_iff_disjoint.mp l).eq_bot,map_bot,mul_zero]
  have w : ν A = r := by
    have t : pad θ (A ⊓ μ.remainder) = 1 := (pad_on θ le_rfl).trans k.measure_top
    rw [show ν A = r * pad θ (A ⊓ μ.remainder) from rfl,t,mul_one]
  have e : ((F.admit m).val.plus ν).onOpens = μ := by
    refine SigmaValuation.ext fun x => ?_
    change (F.admit m).val (openSub x) + ν (openSub x) = μ x
    rw [show (F.admit m).val (openSub x) = μ x from DFunLike.congr_fun (F.admit m).property x]
    by_cases f : μ x = ∞
    · rw [f,top_add]
    rw [z _ (covered_finite f),add_zero]
  refine ⟨⟨_,e⟩,fun u B => ?_,(congrArg₂ (· + ·) (F.admit_self m) w)⟩
  exact (congrArg₂ (· + ·) (F.admit_recovers m u B)
    (z _ (μ.covered_lower inf_le_right (covered_finite u.property)))).trans (add_zero _)

theorem price_finite_iff (pr : SigmaFrame.HasPrincipalIdeals X)
    {t : ℝ≥0∞} (f : t ≠ ∞) :
    (∃ ρ : Extensions μ, F.Matches ρ ∧ ρ.val A = t) ↔
      μ.FiniteCompatible A ∧ F.sum A ≤ t ∧
      (F.sum A = t ∨ IntervalProbability (A ⊓ μ.remainder)) := by
  constructor
  · rintro ⟨ρ,w,rfl⟩
    refine ⟨compatible_of_finite ρ f,F.lower_bound w A,?_⟩
    by_cases z : ρ.val (A ⊓ μ.remainder) = 0
    · exact Or.inl (by rw [decomposition pr w A,z,add_zero])
    exact Or.inr (interval_probability_iff.mpr
      ⟨ρ.val,z,ne_top_of_le_ne_top f (ρ.val.mono inf_le_left)⟩)
  rintro ⟨m,l,k⟩
  rcases k with e|b
  · exact ⟨_,F.admit_recovers m,(F.admit_self m).trans e⟩
  simpa only [add_tsub_cancel_of_le l] using F.increment_price m b (t - F.sum A)

theorem price_infinite_iff :
    (∃ ρ : Extensions μ, F.Matches ρ ∧ ρ.val A = ∞) ↔
      A ∉ μ.covered ∨ F.sum A = ∞ := by
  refine ⟨fun ⟨_,h,k⟩ => or_iff_not_imp_left.mpr fun n =>
    (h.covered (not_not.mp n)).symm.trans k,fun k => ⟨_,F.recover,?_⟩⟩
  by_cases m : A ∈ μ.covered
  · exact (F.value m).trans (k.resolve_left (not_not.mpr m))
  exact F.infinite m

end PatchFamily

end SigmaValuation
end
