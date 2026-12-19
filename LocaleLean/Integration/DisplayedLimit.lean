/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/

import LocaleLean.Integration.IndicatorReports
import LocaleLean.Integration.Polarization

/-! # A displayed martingale limit with dense divergence

The limiting value can itself be observed continuously, even as a
decidable bit. The original finite-prefix prices of that bit can still
have arbitrarily large late swings in every nonempty refined report.
-/

open scoped LocaleIntegral ENNReal Topology
namespace CantorSpace.CountablePrices
open LocaleLean.Integration LocaleLean.Integration.Conditioning
open SigmaValuation SigmaCompleteLattice NoAlarm Filter Reals
noncomputable section

local notation "H" => Hull randomValuation random_fitted

/-- The calibrated price of a hull event on the entire hull is its indicator. -/
theorem price_bit (S : Clopen H) :
    price random_fitted (experiment.density S.elt) = S.χ := by
  have gen : ClopenGenerated H := by
    intro U
    obtain ⟨V, c⟩ := (hull_boolean (μ := randomValuation) random_fitted).exists_isCompl U
    exact ⟨fun _ => ⟨U, V, c⟩, σSup_const U⟩
  have le : NonnegFunction.char S ≤ NonnegFunction.char ⊤ := by
    rw [← NonnegFunction.toLower_le_iff, NonnegFunction.toLower_char,
      NonnegFunction.toLower_char, LocaleLean.LowerFunction.indicator_le_indicator_iff]
    exact le_top
  have bound := NonnegFunction.le_iff.mp le
  rw [NonnegFunction.toC_char (⊤ : Clopen H), Clopen.χ_top] at bound
  have v := experiment.version_of_calibrated random_fitted randomValuation_faithful
    (fitted_of_clopens gen) _ (mass_embed randomValuation random_fitted)
    (hull_determining random_fitted) S.elt (NonnegFunction.char S) bound (fun U => by
      rw [NonnegFunction.toLower_char, layerValuation_indicator, restrict_apply]; rfl)
  rw [NonnegFunction.toC_char] at v
  exact Version.unique random_fitted (faithful _ _) (price_spec random_fitted _) v

variable {ι : Type*} (s : ι → L¹ₗ randomValuation)

/-- Give the observer the limiting value too. -/
def withLimit (x : L¹ₗ randomValuation) : ι ⊕ Unit → L¹ₗ randomValuation :=
  Sum.elim s (fun _ => x)

/-- Even after the exact answer is revealed, the finite-prefix prices
need not have local deadlines anywhere. -/
theorem displayed_limit [Countable ι] :
    ∃ x : L¹ₗ randomValuation,
      coinReports.Martingale (coinReports.prices x) ∧
      (∀ n i, (coinReports.atTime n).quote x i ∈ Set.Icc (0 : ℝ) 1) ∧
      Tendsto (coinReports.prices x) atTop (𝓝 x) ∧
      (∃ C : Clopen (Space random_fitted (withLimit s x)),
        readout random_fitted (withLimit s x) (.inr ()) = C.χ) ∧
      SwingsEverywhere (withLimit s x) x ∧
      randomValuation.outerSub (coinReports.divergence (coinReports.prices x)) = 0 ∧
      IsDense (SigmaSublocale.pullback (base random_fitted (withLimit s x))
        (coinReports.divergence (coinReports.prices x))) := by
  obtain ⟨E, F, c, split⟩ := split_event s
  let S : Clopen H := ⟨E, F, c⟩
  let x := experiment.density E
  let t := withLimit s x
  have added (i) : (∃ j, t i = s j) ∨ price random_fitted (t i) = S.χ := by
    cases i with
    | inl j => exact .inl ⟨j, rfl⟩
    | inr => exact .inr (price_bit S)
  have swings : SwingsEverywhere t x := fun a p h N =>
    dense_after_bit random_fitted s t S added split (fun A ha => swings_hit s c split A ha N p h)
  refine ⟨x, coinReports.martingale_prices x, quotes_bounded E, tendsto_coinPrices x, ?_,
    swings, (coinReports.prices_almostUniformly x).outerSub_divergence,
    dense_divergence t swings⟩
  let J := incl random_fitted t
  let r := readout random_fitted t (.inr ())
  have val : C.pullback J r = S.χ := price_bit S
  have on : J (r (gen 0 2)) = E := by
    refine (DFunLike.congr_fun val _).trans ?_
    rw [Clopen.χ_gen, Clopen.charFun_apply]
    norm_num [Clopen.partialChar, S]
  have off : J (r (gen (-1) 1)) = F := by
    refine (DFunLike.congr_fun val _).trans ?_
    rw [Clopen.χ_gen, Clopen.charFun_apply]
    norm_num [Clopen.partialChar, S]
  have comp : IsCompl (r (gen 0 2)) (r (gen (-1) 1)) := by
    have inj : Function.Injective J := incl_injective random_fitted t
    apply IsCompl.of_eq
    · apply inj
      rw [J.map_inf, J.map_bot, on, off, c.inf_eq_bot]
    · apply inj
      rw [J.map_sup, J.map_top, on, off, c.sup_eq_top]
  let C₀ : Clopen (Space random_fitted t) := ⟨_, _, comp⟩
  have eq : C₀.map J = S := Clopen.ext on
  refine ⟨C₀, ?_⟩
  have a : C.pullback J r = C.pullback J C₀.χ := by rw [val, Clopen.pullback_char, eq]
  exact DFunLike.ext _ _ fun W => incl_injective random_fitted t (DFunLike.congr_fun a W)

end
end CantorSpace.CountablePrices
