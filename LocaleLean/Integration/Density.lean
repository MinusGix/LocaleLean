/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.Indefinite

/-! # Integration against a simple density

For nonnegative simple functions `f` and `g`, integrating `g` against the
valuation weighted by `f` equals integrating `f * g` against the original
valuation. Consequently, successive weightings multiply the densities.
These identities allow infinite values and need no finite-measure hypothesis.
-/

universe u
namespace LocaleLean.Integration
open Reals
variable {X : Type u} [SigmaFrame X]

namespace SimpleRep

/-- Products of nonnegative expressions have nonnegative coefficients. -/
theorem Nonneg.mul {s t : SimpleRep X} (hs : Nonneg s) (ht : Nonneg t) :
    Nonneg (mul s t) := by
  intro a ha
  obtain ⟨b, hb, ha⟩ := List.mem_flatMap.mp ha
  exact ((ht.inter b.2).scale (hs b hb)) a ha

/-- Expand a weighted-valuation sum into the finite product expression. -/
theorem weightedSum_density (μ : SigmaValuation X) {f : C X} (hf : IsNonnegSimple f)
    {s : SimpleRep X} (hs : s.Nonneg) (he : s.eval = f)
    {t : SimpleRep X} (ht : t.Nonneg) :
    weightedSum (simpleIntegralValuation μ f hf) t = weightedSum μ (mul t s) := by
  induction t with
  | nil => rfl
  | cons a t ih =>
    change ENNReal.ofReal (a.1 : ℝ) * simpleIntegralOn μ a.2.elt f hf +
      weightedSum (simpleIntegralValuation μ f hf) t =
      weightedSum μ (scale a.1 (inter a.2 s) ++ mul t s)
    rw [weightedSum_append, weightedSum_scale μ (ht a List.mem_cons_self),
      ih (fun b hb => ht b (List.mem_cons_of_mem _ hb))]
    congr 1
    rw [simpleIntegralOn, simpleIntegral_eq_weightedSum_of_nonneg _ hf hs he,
      weightedSum_restrict]

end SimpleRep

/-- Nonnegative simple functions are closed under multiplication. -/
theorem IsNonnegSimple.mul {f g : C X} (hf : IsNonnegSimple f) (hg : IsNonnegSimple g) :
    IsNonnegSimple (f * g) := by
  obtain ⟨s, _, hs, rfl⟩ := hf
  obtain ⟨t, _, ht, rfl⟩ := hg
  simpa using IsNonnegSimple.of_rep (hs.mul ht)

/-- The simple-density formula: weighting the valuation moves the density into the integrand. -/
theorem simpleIntegral_density (μ : SigmaValuation X) {f g : C X}
    (hf : IsNonnegSimple f) (hg : IsNonnegSimple g) :
    simpleIntegral (simpleIntegralValuation μ f hf) g hg =
      simpleIntegral μ (f * g) (hf.mul hg) := by
  rw [simpleIntegral_eq_weightedSum_of_nonneg _ hg hg.choose_spec.2.1 hg.choose_spec.2.2,
    SimpleRep.weightedSum_density μ hf hf.choose_spec.2.1 hf.choose_spec.2.2 hg.choose_spec.2.1]
  symm
  apply simpleIntegral_eq_weightedSum_of_nonneg μ _
    (hg.choose_spec.2.1.mul hf.choose_spec.2.1)
  rw [SimpleRep.eval_mul, hg.choose_spec.2.2, hf.choose_spec.2.2, mul_comm]

/-- The same density formula holds over any open integration region. -/
theorem simpleIntegralOn_density (μ : SigmaValuation X) (U : X) {f g : C X}
    (hf : IsNonnegSimple f) (hg : IsNonnegSimple g) :
    simpleIntegralOn (simpleIntegralValuation μ f hf) U g hg =
      simpleIntegralOn μ U (f * g) (hf.mul hg) := by
  unfold simpleIntegralOn
  rw [simpleIntegralValuation_restrict, simpleIntegral_density]

/-- Weighting twice is exactly weighting once by the product of the densities. -/
theorem simpleIntegralValuation_density (μ : SigmaValuation X) {f g : C X}
    (hf : IsNonnegSimple f) (hg : IsNonnegSimple g) :
    simpleIntegralValuation (simpleIntegralValuation μ f hf) g hg =
      simpleIntegralValuation μ (f * g) (hf.mul hg) := by
  ext U
  exact simpleIntegralOn_density μ U hf hg

/-- The order of two simple-density weightings does not affect the valuation. -/
theorem simpleIntegralValuation_density_comm (μ : SigmaValuation X) {f g : C X}
    (hf : IsNonnegSimple f) (hg : IsNonnegSimple g) :
    simpleIntegralValuation (simpleIntegralValuation μ f hf) g hg =
      simpleIntegralValuation (simpleIntegralValuation μ g hg) f hf := by
  rw [simpleIntegralValuation_density, simpleIntegralValuation_density]
  simp only [mul_comm]

end LocaleLean.Integration
