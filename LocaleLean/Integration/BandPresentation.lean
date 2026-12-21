/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.BandSlice

/-! # Full conditioning and the Boolean algebra of probability bands

For any finite law the principal band, regarded as an element of the
band algebra, supports a measured Boolean presentation. For a control
law the whole algebra is such a presentation. On fitted σ-frames these
identify full conditioning, fixing all the original tests and prices.
-/

open scoped ENNReal
open SigmaCompleteLattice
noncomputable section
namespace SigmaValuation.FiniteLaw
variable {X : Type*} [SigmaFrame X]
  {μ ν ρ τ : FiniteLaw X} {A B : SigmaSublocale X}
open LocaleLean.Integration.Conditioning
open SigmaSublocale (IsFitted)
namespace Band

def presentation (μ : FiniteLaw X) : Presentation μ.val (measureBelow μ) where
  map := (cut (principal μ)).asSigma.comp (observations X)
  mass x := (measure_cut μ _).trans (observation_price _ x)
  faithful := measure_faithful μ
  boolean := inferInstance
  generates := measured_generation (measure_faithful μ) _ (cut_onto _)

def whole (h : μ.Controls) : Presentation μ.val μ.bandLaw.val where
  map := observations X
  mass := observation_price μ
  faithful := band_faithful.mpr h
  boolean := inferInstance
  generates := measured_generation (band_faithful.mpr h) (CompleteLatticeHom.id _)
    Function.surjective_id

variable (fit : IsFitted X)

def fullBelow (μ : FiniteLaw X) : Full μ.val fit ≃o Set.Iic (principal μ) :=
  (presentation μ).equiv fit

theorem fullBelow_mass (μ : FiniteLaw X) (A : Full μ.val fit) :
    μ.bandLaw (fullBelow fit μ A).val = fullLaw μ.val fit A :=
  (presentation μ).comparison_mass fit A

theorem fullBelow_step (μ : FiniteLaw X) (x : X) :
    (fullBelow fit μ (step μ.val fit x)).val = principal μ ⊓ observations X x :=
  congrArg Subtype.val ((presentation μ).comparison_step fit x)

def fullBands (h : μ.Controls) : Full μ.val fit ≃o Band X := (whole h).equiv fit

theorem fullBands_mass (h : μ.Controls) (A : Full μ.val fit) :
    μ.bandLaw (fullBands fit h A) = fullLaw μ.val fit A := (whole h).comparison_mass fit A

theorem fullBands_step (h : μ.Controls) (x : X) :
    fullBands fit h (step μ.val fit x) = observations X x := (whole h).comparison_step fit x

theorem controls_of_universal (u : UniversalExtension X) (h : Random.IsFaithful μ.val) :
    μ.Controls := fun _ => (ac_iff_carrier u).mpr (le_top.trans ((carrier_top μ).mpr h).ge)

end Band
end SigmaValuation.FiniteLaw
end
