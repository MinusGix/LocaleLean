/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.Pullback
import LocaleLean.Measure.RandomQuotient

/-! # Simple integration on the random quotient

The source must be fitted and its valuation finite. These are the hypotheses
of the compatible quotient valuation, not requirements of generic transport.
-/
universe u
namespace Random
open LocaleLean.Integration Reals SigmaSublocale SigmaValuation
variable {X : Type u} [SigmaFrame X] (μ : SigmaValuation X) [IsFiniteValuation μ]

/-- Nonnegative simple integrals survive passage to the random quotient. -/
theorem simpleIntegral_quotient (hfit : SigmaSublocale.IsFitted X) {f : C X}
    (hf : IsNonnegSimple f) :
    simpleIntegral (quotientValuation μ hfit)
      (C.pullback (Quotient.mkHom (ran μ)) f) (hf.pullback _) = simpleIntegral μ f hf :=
  simpleIntegral_pullback μ (quotientValuation μ hfit) (Quotient.mkHom (ran μ))
    (fun _ => rfl) hf

/-- Signed integrability is preserved by the random quotient map. -/
theorem simpleIntegrable_quotient (hfit : SigmaSublocale.IsFitted X) {f : C X}
    (hf : SimpleIntegrable μ f) :
    SimpleIntegrable (quotientValuation μ hfit) (C.pullback (Quotient.mkHom (ran μ)) f) :=
  hf.pullback (Quotient.mkHom (ran μ)) (fun _ => rfl)

/-- Signed simple expectations agree with their quotient expectations. -/
theorem signedSimpleIntegral_quotient (hfit : SigmaSublocale.IsFitted X) {f : C X}
    (hf : SimpleIntegrable μ f) :
    signedSimpleIntegral (quotientValuation μ hfit)
      (C.pullback (Quotient.mkHom (ran μ)) f) (simpleIntegrable_quotient μ hfit hf) =
      signedSimpleIntegral μ f hf :=
  signedSimpleIntegral_pullback μ (quotientValuation μ hfit) (Quotient.mkHom (ran μ))
    (fun _ => rfl) hf

end Random
