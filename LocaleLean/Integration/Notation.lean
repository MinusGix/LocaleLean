/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.Layer

/-! # Optional notation for pointfree integration

Use `open scoped LocaleIntegral`. The integrand is already a map, so there is
no point variable to bind. For `f g : 𝓛₊ X` write `∫ₗ f ∂μ` for the integral,
`∫ₗ[U] f ∂μ` over an open U and `∫ₗ f ∂(g •ₗ μ)` with density g.
-/

scoped[LocaleIntegral] notation "𝓛₊" => LocaleLean.LowerFunction
scoped[LocaleIntegral] notation "𝟙ₒ" => LocaleLean.LowerFunction.indicator
scoped[LocaleIntegral] notation:73 g:74 " •ₗ " μ:73 => LocaleLean.Integration.layerValuation μ g
scoped[LocaleIntegral] notation:max "∫ₗ " f:60 " ∂" μ:71 => LocaleLean.Integration.layerIntegral μ f
scoped[LocaleIntegral] notation:max "∫ₗ[" U "] " f:60 " ∂" μ:71 =>
  LocaleLean.Integration.layerIntegral (SigmaValuation.restrict μ U) f
