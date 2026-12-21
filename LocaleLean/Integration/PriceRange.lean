/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.PriceArithmetic

/-! # All possible prices at a fixed region

For an observable law passing the local tests, consider extensions
preserving filtered infima with a finite member. The finite prices
either do not exist, equal a single forced value, or fill the ray
above that value. The distinction is whether the remainder can
receive a positive finite charge.
-/

open scoped ENNReal
open SigmaCompleteLattice
noncomputable section
namespace SigmaValuation
open SigmaSublocale (openSub closedSub openSub_inf openSub_mono openSub_bot openSub_top)
open FiniteLaw
variable {X : Type*} [SigmaFrame X] {μ : SigmaValuation X}
variable {A B : SigmaSublocale X}

def Chargeable (B : SigmaSublocale X) :=
  ∃ ν : SigmaValuation (SigmaSublocale X), ν.IsCocontinuousOnFinite ∧ ν B ≠ 0 ∧ ν B ≠ ∞

def AdmitsPrice (μ : SigmaValuation X) (A : SigmaSublocale X) (t : ℝ≥0∞) :=
  ∃ ρ : Extensions μ, ρ.val.IsCocontinuousOnFinite ∧ ρ.val A = t

variable {t : ℝ≥0∞}

theorem extend_residue (ρ : Extensions μ) (c : ρ.val.IsCocontinuousOnFinite)
    (ν : SigmaValuation (SigmaSublocale X)) (k : ν.IsCocontinuousOnFinite) (r : ℝ≥0∞)
    (f : r ≠ ∞) (A : SigmaSublocale X) :
    μ.AdmitsPrice A (ρ.val A + r * ν (A ⊓ μ.remainder)) := by
  let τ := (ν.slice μ.remainder_distributes).times r
  have e : (ρ.val.plus τ).onOpens = μ := by
    apply SigmaValuation.ext
    intro x
    change ρ.val (openSub x) + r * ν (openSub x ⊓ μ.remainder) = μ x
    rw [show ρ.val (openSub x) = μ x from DFunLike.congr_fun ρ.property x]
    by_cases h : μ x = ∞
    · rw [h,top_add]
    rw [disjoint_iff.mp (covered_iff_disjoint.mp (covered_finite h)),map_bot,mul_zero,add_zero]
  exact ⟨⟨_,e⟩,c.plus ((slice_cocontinuous k _).times f),rfl⟩

namespace LocalImplications
variable (h : μ.LocalImplications)
include h

theorem decomposition (ρ : Extensions μ) (c : ρ.val.IsCocontinuousOnFinite) (f : ρ.val A ≠ ∞) :
    ρ.val A = h.system.sum A + ρ.val (A ⊓ μ.remainder) := by
  have e : (PatchFamily.ofExtension ρ).sum A = h.system.sum A :=
    iSup_congr fun u => h.agrees_locally ρ c u A
  exact (split_finite ρ c f).trans (congrArg (· + ρ.val (A ⊓ μ.remainder)) e)

theorem price_infinite_iff :
    μ.AdmitsPrice A ∞ ↔ A ∉ μ.covered ∨ h.system.sum A = ∞ := by
  constructor
  · rintro ⟨ρ,c,e⟩
    exact or_iff_not_imp_left.mpr fun n =>
      ((h.agrees_locally ρ c).covered (not_not.mp n)).symm.trans e
  intro k
  refine ⟨_,h.cocontinuous,?_⟩
  by_cases m : A ∈ μ.covered
  · exact (h.system.value m).trans (k.resolve_left (not_not.mpr m))
  exact h.uncovered m

theorem price_finite_iff (f : t ≠ ∞) :
    μ.AdmitsPrice A t ↔ μ.FiniteCompatible A ∧ h.system.sum A ≤ t ∧
      (h.system.sum A = t ∨ Chargeable (A ⊓ μ.remainder)) := by
  constructor
  · rintro ⟨ρ,c,rfl⟩
    refine ⟨compatible_of_finite ρ f,h.system.lower_bound (h.agrees_locally ρ c) A,?_⟩
    by_cases z : ρ.val (A ⊓ μ.remainder) = 0
    · exact Or.inl (by rw [h.decomposition ρ c f,z,add_zero])
    exact Or.inr ⟨ρ.val,c,z,ne_top_of_le_ne_top f (ρ.val.mono inf_le_left)⟩
  rintro ⟨m,l,k⟩
  have c := h.system.admit_cocontinuous m (fun u => (h.patch u).cocontinuous)
  rcases k with e|⟨ν,g,pos,fin⟩
  · exact ⟨_,c,(h.system.admit_self m).trans e⟩
  let r := (t - h.system.sum A) / ν (A ⊓ μ.remainder)
  have j : r ≠ ∞ := ENNReal.div_ne_top (ENNReal.sub_ne_top f) pos
  have a := extend_residue _ c ν g r j A
  rwa [h.system.admit_self m,show r * ν (A ⊓ μ.remainder) = t - h.system.sum A from
    ENNReal.div_mul_cancel pos fin,add_tsub_cancel_of_le l] at a

theorem zero_iff :
    μ.AdmitsPrice A 0 ↔ μ.FiniteCompatible A ∧ h.system.sum A = 0 := by
  rw [h.price_finite_iff ENNReal.zero_ne_top,nonpos_iff_eq_zero]
  tauto

end LocalImplications

end SigmaValuation
end
