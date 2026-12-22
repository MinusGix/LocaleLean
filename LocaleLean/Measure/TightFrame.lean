/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Coordinates in which given vectors behave like a unit basis

Vectors `v i` that span a space are the images of the unit vectors of `ℝ ^ d` under a
linear map. Project the unit vectors to the orthogonal complement of its kernel, which is a
copy of the space. There the squares of the inner products with the projected vectors add up
to the squared length, as for an orthonormal basis (`exists_tight`).
-/

open Module
open scoped RealInnerProductSpace

/-- **Tight coordinates.** If the vectors `v i` span `E`, there are linear coordinates `L`
on `E` in which the vectors `L (v i)` have length at most one, their squared lengths add up to
the dimension, and the squares of the inner products with them add up to the squared length. -/
theorem exists_tight {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {d : ℕ} {v : Fin d → E} (sp : Submodule.span ℝ (Set.range v) = ⊤) :
    ∃ L : E →ₗ[ℝ] EuclideanSpace ℝ (Fin d), Function.Injective L ∧ (∀ i, ‖L (v i)‖ ≤ 1) ∧
      ∑ i, ‖L (v i)‖ ^ 2 = finrank ℝ E ∧ ∀ x, ∑ i, ⟪L x, L (v i)⟫ ^ 2 = ‖L x‖ ^ 2 := by
  classical
  let F := EuclideanSpace ℝ (Fin d)
  let e := EuclideanSpace.basisFun (Fin d) ℝ
  let Φ : F →ₗ[ℝ] E := e.toBasis.constr ℝ v
  have Φe (i) : Φ (e i) = v i := by
    rw [← e.coe_toBasis]; exact e.toBasis.constr_basis ℝ v i
  have sur : LinearMap.range Φ = ⊤ := by rw [Basis.constr_range, sp]
  obtain ⟨M, hM⟩ := Φ.exists_rightInverse_of_surjective sur
  let W := (LinearMap.ker Φ)ᗮ
  let P := W.starProjection
  have ker (c : F) (h : Φ c = 0) : P c = 0 := by
    rw [Submodule.starProjection_apply_eq_zero_iff, Submodule.orthogonal_orthogonal]
    exact h
  have ΦP (c : F) : Φ (P c) = Φ c := by
    have h := W.sub_starProjection_mem_orthogonal c
    rw [Submodule.orthogonal_orthogonal, LinearMap.mem_ker, map_sub, sub_eq_zero] at h
    exact h.symm
  let L : E →ₗ[ℝ] F := P.toLinearMap ∘ₗ M
  have ΦL (x) : Φ (L x) = x := (ΦP _).trans (LinearMap.congr_fun hM x)
  have Lv (i) : L (v i) = P (e i) := by
    refine sub_eq_zero.mp ?_
    change P (M (v i)) - P (e i) = 0
    rw [← map_sub]
    refine ker _ ?_
    rw [map_sub, Φe, sub_eq_zero]
    exact LinearMap.congr_fun hM (v i)
  have LW (x) : P (L x) = L x := W.starProjection_eq_self_iff.mpr (W.starProjection_apply_mem _)
  have dim : finrank ℝ W = finrank ℝ E := by
    have h1 := (LinearMap.ker Φ).finrank_add_finrank_orthogonal
    have h2 := Φ.finrank_range_add_finrank_ker
    rw [sur, finrank_top] at h2
    change finrank ℝ (LinearMap.ker Φ) + finrank ℝ W = _ at h1
    omega
  refine ⟨L, Function.LeftInverse.injective ΦL, fun i => ?_, ?_, fun x => ?_⟩
  · rw [Lv]
    exact (W.norm_starProjection_apply_le _).trans_eq (e.orthonormal.1 i)
  · let b := stdOrthonormalBasis ℝ W
    have one (i) : ‖L (v i)‖ ^ 2 = ∑ j, ⟪(b j : F), e i⟫ ^ 2 := by
      rw [Lv]
      have := b.sum_sq_inner_right ⟨P (e i), W.starProjection_apply_mem _⟩
      rw [← Submodule.norm_coe] at this
      rw [← this]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Submodule.coe_inner, ← W.inner_starProjection_left_eq_right,
        W.starProjection_eq_self_iff.mpr (b j).2]
    simp only [one]
    rw [Finset.sum_comm]
    have two (j) : ∑ i, ⟪(b j : F), e i⟫ ^ 2 = 1 := by
      rw [e.sum_sq_inner_left, Submodule.norm_coe, b.orthonormal.1 j, one_pow]
    simp only [two]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_one, dim]
  · rw [← e.sum_sq_inner_left (L x)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Lv, ← W.inner_starProjection_left_eq_right, LW]
