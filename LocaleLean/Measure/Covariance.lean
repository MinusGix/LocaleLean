/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.QuadraticForm.Basic
import Mathlib.MeasureTheory.Function.L2Space

/-! # Coordinates in which a random vector has unit covariance

If a random vector `ξ` has a finite second moment and does not stay in a hyperplane, there are
linear coordinates `L` in which the mean of `⟪y, L ξ⟫ ^ 2` is `|y| ^ 2` for each `y`
(`exists_unit_covariance`). They come from a basis that is orthogonal for the covariance.
-/

open MeasureTheory Module
open scoped RealInnerProductSpace

namespace Energy
variable {α E : Type*} [MeasurableSpace α] {m : Measure α} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {ξ : α → E}

theorem exists_unit_covariance (hξ : MemLp ξ 2 m)
    (free : ∀ u : E, (∀ᵐ a ∂m, ⟪u, ξ a⟫ = 0) → u = 0) :
    ∃ L : E ≃L[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ E)),
      (∀ y, ∫ a, ⟪y, L (ξ a)⟫ ^ 2 ∂m = ‖y‖ ^ 2) ∧ ∫ a, ‖L (ξ a)‖ ^ 2 ∂m = finrank ℝ E := by
  classical
  have mem (u : E) : MemLp (fun a => ⟪u, ξ a⟫) 2 m := hξ.const_inner u
  have int (u w : E) : Integrable (fun a => ⟪u, ξ a⟫ * ⟪w, ξ a⟫) m := (mem u).integrable_mul (mem w)
  let B : LinearMap.BilinForm ℝ E := LinearMap.mk₂ ℝ (fun u w => ∫ a, ⟪u, ξ a⟫ * ⟪w, ξ a⟫ ∂m)
    (fun u u' w => by
      simp only [inner_add_left, add_mul]; exact integral_add (int _ _) (int _ _))
    (fun c u w => by
      simp only [real_inner_smul_left, mul_assoc]; exact integral_const_mul _ _)
    (fun u w w' => by
      simp only [inner_add_left, mul_add]; exact integral_add (int _ _) (int _ _))
    (fun c u w => by
      simp only [real_inner_smul_left, mul_left_comm]; exact integral_const_mul _ _)
  have Bd (u w) : B u w = ∫ a, ⟪u, ξ a⟫ * ⟪w, ξ a⟫ ∂m := rfl
  have sym : LinearMap.IsSymm B := ⟨fun u w => by simp only [Bd, RingHom.id_apply, mul_comm]⟩
  have pos (u : E) (hu : u ≠ 0) : 0 < B u u := by
    have n0 : 0 ≤ B u u := integral_nonneg fun a => mul_self_nonneg _
    refine lt_of_le_of_ne n0 fun z => hu (free u ?_)
    have := (integral_eq_zero_iff_of_nonneg (fun a => mul_self_nonneg _) (int u u)).mp z.symm
    exact this.mono fun a ha => mul_self_eq_zero.mp ha
  have : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero
  obtain ⟨v, hv⟩ := LinearMap.BilinForm.exists_orthogonal_basis (B := B) sym
  let c (i) : ℝ := (√(B (v i) (v i)))⁻¹
  have cp (i) : 0 < c i := inv_pos.mpr (Real.sqrt_pos.mpr (pos _ (v.ne_zero i)))
  let u (i) : E := c i • v i
  have uu (i j) : B (u i) (u j) = if i = j then 1 else 0 := by
    simp only [u, map_smul, LinearMap.smul_apply, smul_eq_mul]
    split
    · rename_i h; subst h
      have s := Real.mul_self_sqrt (pos _ (v.ne_zero i)).le
      have n := (Real.sqrt_pos.mpr (pos _ (v.ne_zero i))).ne'
      simp only [c]
      field_simp
      rw [sq]; exact s.symm
    · rename_i h
      rw [show B (v i) (v j) = 0 from hv h]; ring
  let n := finrank ℝ E
  let L0 : E →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm.toLinearMap ∘ₗ
      LinearMap.pi fun i => (innerₛₗ ℝ (u i))
  have L0a (x i) : L0 x i = ⟪u i, x⟫ := rfl
  have inj : Function.Injective L0 := by
    refine (injective_iff_map_eq_zero L0).mpr fun x hx => ?_
    refine InnerProductSpace.ext_inner_left_basis v ?_
    intro i
    have h : L0 x i = 0 := by rw [hx]; rfl
    rw [L0a, real_inner_smul_left] at h
    rw [inner_zero_right]
    exact (mul_eq_zero.mp h).resolve_left (cp i).ne'
  let L1 := LinearEquiv.ofInjectiveOfFinrankEq L0 inj (by simp [n])
  let L := L1.toContinuousLinearEquiv
  have La (x i) : L x i = ⟪u i, x⟫ := rfl
  refine ⟨L, fun y => ?_, ?_⟩
  · have e (a) : ⟪y, L (ξ a)⟫ = ⟪∑ i, y i • u i, ξ a⟫ := by
      rw [PiLp.inner_apply, sum_inner]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [La, real_inner_smul_left (u i)]
      simp [mul_comm]
    simp only [e, sq]
    rw [← Bd, map_sum]
    have : ∀ i, B (∑ j, y j • u j) (y i • u i) = y i ^ 2 := fun i => by
      rw [map_smul, map_sum, LinearMap.sum_apply]
      simp only [map_smul, LinearMap.smul_apply, uu, smul_eq_mul]
      simp [sq]
    simp only [this]
    rw [← sq, EuclideanSpace.norm_sq_eq]
    simp
  · have e (a) : ‖L (ξ a)‖ ^ 2 = ∑ i, ⟪u i, ξ a⟫ * ⟪u i, ξ a⟫ := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [La, Real.norm_eq_abs, sq_abs, sq]
    simp only [e]
    rw [integral_finsetSum _ fun i _ => int _ _]
    simp only [← Bd, uu, ite_true]
    simp

end Energy
