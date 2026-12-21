/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.MotionOpens
import LocaleLean.Integration.NoAlarmMartingale
import LocaleLean.Integration.CoframeLaws

/-! # Uniqueness of the flip-invariant coin law

Calculations inside finite observations suffice to identify the
valuation even when the competing valuation is initially arbitrary.
-/

open SigmaValuation
open scoped ENNReal
namespace LocaleLean.Integration
variable {X : Type*} [SigmaFrame X] {μ ν ρ : SigmaValuation X}

theorem Observation.ext_decided (P : Observation μ) (h : ∀ i, ν (P.cell i) = ρ (P.cell i))
    {W : X} (d : P.Decides W) : ν W = ρ W := by
  have e (τ : SigmaValuation X) : ∑ i, τ (W ⊓ P.cell i) = τ W := by
    simpa only [restrict_apply,inf_top_eq] using P.sum_mass (τ.restrict W)
  rw [← e ν,← e ρ]
  apply Finset.sum_congr rfl
  intro i _
  rcases d i with a | b
  · rw [inf_eq_right.mpr a,h]
  rw [b.symm.eq_bot,ν.map_bot,ρ.map_bot]

theorem ObservationFiltration.ext_cells {F : ObservationFiltration μ} (gen : F.Generates)
    (h : ∀ n i, ν ((F.atTime n).cell i) = ρ ((F.atTime n).cell i)) : ν = ρ := by
  apply SigmaValuation.ext
  intro u
  obtain ⟨V,m,rfl,d⟩ := (gen u).approx
  rw [ν.σcontinuous m,ρ.σcontinuous m]
  apply iSup_congr
  intro i
  obtain ⟨n,k⟩ := d i
  exact (F.atTime n).ext_decided (h n) k

theorem Observation.uniform (P : Observation μ) (c : ν ⊤ = ρ ⊤)
    (v : ∀ i j, ν (P.cell i) = ν (P.cell j)) (w : ∀ i j, ρ (P.cell i) = ρ (P.cell j))
    (i : P.Index) : ν (P.cell i) = ρ (P.cell i) := by
  let : Nonempty P.Index := ⟨i⟩
  have h := (P.sum_mass ν).trans (c.trans (P.sum_mass ρ).symm)
  rw [Finset.sum_congr rfl (fun j _ => v j i),Finset.sum_congr rfl (fun j _ => w j i),
    Finset.sum_const,Finset.sum_const,nsmul_eq_mul,nsmul_eq_mul,Finset.card_univ] at h
  exact (ENNReal.mul_right_inj (by exact_mod_cast Fintype.card_ne_zero) (by simp)).mp h

end LocaleLean.Integration

open Order SigmaValuation SigmaSublocale SigmaCompleteLattice LocaleLean.Integration
noncomputable section
namespace CantorSpace.NullPieces
open NoAlarm Toggle
local notation "X" => RandomOpens
local notation "L" => SigmaSublocale X
local notation "μ" => randomValuation

theorem flip_regular {n : ℕ} (w z : Fin n → Bool) :
    ∃ s : Set ℕ, s.Finite ∧
      flip s (randomMap (prefixCylinder w).elt) = randomMap (prefixCylinder z).elt := by
  let s : Set ℕ := {i | ∃ h : i < n, w ⟨i,h⟩ ≠ z ⟨i,h⟩}
  refine ⟨s,(Set.finite_Iio n).subset (by rintro i ⟨h,_⟩; exact h),?_⟩
  change randomMap (TopologicalSpace.Opens.comap (bits s) (prefixCylinder w).elt) = _
  apply congrArg randomMap
  ext x
  change bits s x ∈ (prefixCylinder w).elt ↔ x ∈ (prefixCylinder z).elt
  rw [mem_prefix,mem_prefix]
  apply forall_congr'
  intro i
  have e : i.val ∈ s ↔ w i ≠ z i :=
    ⟨by rintro ⟨_,h⟩; exact h,fun h => ⟨i.isLt,h⟩⟩
  rw [bits_apply]
  simp only [e]
  cases w i <;> cases z i <;> cases x i <;> decide

theorem flip_invariant {ν : SigmaValuation X} (one : ν ⊤ = 1)
    (k : ∀ s : Set ℕ, s.Finite → ∀ u, ν (flip s u) = ν u) : ν = μ := by
  apply ObservationFiltration.ext_cells coinReports_generate
  intro n
  refine (prefixObservation n).uniform (one.trans IsProbabilityValuation.measure_top.symm)
    (fun i j => ?_) (fun i j => ?_)
  · obtain ⟨s,fin,h⟩ := flip_regular (n := n) i j
    exact (k _ fin _).symm.trans (congrArg ν h)
  obtain ⟨s,_,h⟩ := flip_regular (n := n) i j
  exact (flip_mass _ _).symm.trans (congrArg (μ) h)

theorem FairMotion.price {F : L → L} (h : FairMotion F) (D : L) :
    (μ).outerSub (F D) = (μ).outerSub D := by
  obtain ⟨f,p,rfl⟩ := h
  rw [(coframe_pullback f).outer (μ) random_fitted random_fitted]
  have eq : (coframe_pullback f).law (μ) random_fitted = μ := by
    apply SigmaValuation.ext
    intro x
    rw [Order.IsCoframeMap.law_apply,pullback_openSub,(μ).outerSub_openSub,p]
  rw [eq]

end CantorSpace.NullPieces
end
