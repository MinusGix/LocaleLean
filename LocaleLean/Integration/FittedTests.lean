/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.RadonNikodym
import LocaleLean.Integration.L1Tests

/-! # The norm from open tests on a fitted base

The variation test for finite open bets may select a complemented sublocale.
Enlarge that sublocale to an open at arbitrarily small cost to the negative
law. The positive law can only gain. Uniform approximation on complemented
sublocales gives the resulting open-test formula for every signed class.
-/

open scoped LocaleIntegral ENNReal
namespace LocaleLean.Integration
open SigmaValuation SigmaSublocale SignedLayer
noncomputable section
variable {X : Type*} [SigmaFrame X] {μ : SigmaValuation X} [IsFiniteValuation μ]
  (fit : IsFitted X)

include fit in
/-- The least bound on the signed open tests is attained as the norm
of the density. The two input laws need not be mutually singular. -/
theorem signed_density (ν ρ : SigmaValuation X) [IsFiniteValuation ν] [IsFiniteValuation ρ]
    (hn : Random.ran ν ≤ Random.ran μ) (hr : Random.ran ρ ≤ Random.ran μ) :
    ∃ x : L¹ₗ μ, (∀ U, x.integralOn U = (ν U).toReal - (ρ U).toReal) ∧
      ∀ b : ℝ, (∀ U, 2 * ((ν U).toReal - (ρ U).toReal) -
        ((ν ⊤).toReal - (ρ ⊤).toReal) ≤ b) → ‖x‖ ≤ b := by
  obtain ⟨s, hs, a⟩ := density_with_approximation μ ν fit hn
  obtain ⟨t, ht, c⟩ := density_with_approximation μ ρ fit hr
  refine ⟨s - t, fun U => ?_, fun b hb => ?_⟩
  · rw [← integralOnL_apply, map_sub, integralOnL_apply, integralOnL_apply, hs, ht]
  by_contra! lt
  let ε := (‖s - t‖ - b) / 11
  have he : 0 < ε := by unfold ε; linarith
  obtain ⟨x, near, f, hf, hx, ef⟩ := a ε he
  obtain ⟨y, close, g, hg, hy, eg⟩ := c ε he
  have test (U) : (x - y).integralOn U = f (openSub U) - g (openSub U) := by
    rw [← integralOnL_apply, map_sub, integralOnL_apply, integralOnL_apply, hx, hy]
  obtain ⟨Z, hz, bound⟩ := (hf.sub hg).norm_test fit test
  obtain ⟨U, le, small⟩ := subMass.approx ρ Z he
  have pos := subMass.mono ν le
  rw [subMass.opened] at pos
  have top : IsComplemented (⊤ : SigmaSublocale X) := ⟨_, isCompl_top_bot⟩
  have cap : ‖x - y‖ ≤ b + 8 * ε := by
    have u := hb U
    rw [← subMass.top, ← subMass.top] at u
    linarith only [u, bound, pos, small, (abs_lt.mp (ef Z hz)).2, (abs_lt.mp (eg Z hz)).1,
      (abs_lt.mp (ef ⊤ top)).1, (abs_lt.mp (eg ⊤ top)).2]
  have approx := norm_sub_le (s - x) (t - y)
  rw [show s - x - (t - y) = s - t - (x - y) by abel] at approx
  linarith only [norm_sub_norm_le (s - t) (x - y), approx, cap, near, close,
    show 11 * ε = ‖s - t‖ - b by unfold ε; ring, he]

/-- A full open has no effect on the integral of any nonnegative test. -/
theorem weighted_full {V : X} (hv : μ V = μ ⊤) (f : 𝓛₊ X) :
    (f •ₗ μ) V = (f •ₗ μ) ⊤ := by
  have eq : μ.restrict V = μ := by
    ext W
    have top : μ (V ⊔ W) = μ ⊤ :=
      le_antisymm (μ.le_map_top _) (hv.ge.trans (μ.mono le_sup_left))
    have h := μ.modular V W
    rw [hv, top] at h
    exact (WithTop.add_left_cancel (μ.measure_ne_top _) h).symm
  rw [layerValuation_apply, eq, layerValuation_top]

include fit in
theorem SignedLayer.norm_le_of_fitted_tests (x : L¹ₗ μ) {b : ℝ}
    (h : ∀ U, 2 * x.integralOn U - x.integral ≤ b) : ‖x‖ ≤ b := by
  induction x using Quotient.inductionOn with
  | _ p =>
    let : IsFiniteValuation (p.pos •ₗ μ) := ⟨p.pos_fin_on _⟩
    let : IsFiniteValuation (p.neg •ₗ μ) := ⟨p.neg_fin_on _⟩
    obtain ⟨y, hy, bound⟩ := signed_density (μ := μ) fit (p.pos •ₗ μ) (p.neg •ₗ μ)
      ((Random.ran_le_iff_full μ fit _).mpr fun _ e => weighted_full e _)
      ((Random.ran_le_iff_full μ fit _).mpr fun _ e => weighted_full e _)
    have eq : y = mk p := SignedLayer.ext hy
    rw [eq] at bound
    exact bound b h

include fit in
theorem SignedLayer.norm_eq_iSup_fitted (x : L¹ₗ μ) :
    ‖x‖ = ⨆ U : X, 2 * x.integralOn U - x.integral := by
  have bdd : BddAbove (Set.range fun U => 2 * x.integralOn U - x.integral) :=
    ⟨‖x‖, by rintro _ ⟨U, rfl⟩; exact x.test_le_norm U⟩
  exact le_antisymm (norm_le_of_fitted_tests fit x fun U => le_ciSup bdd U)
    (ciSup_le fun U => x.test_le_norm U)

end
end LocaleLean.Integration
