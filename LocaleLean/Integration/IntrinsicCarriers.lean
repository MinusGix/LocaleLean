/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.ExtensionTransport
import LocaleLean.Integration.OutsideProbability
import LocaleLean.Measure.QuotientValuation

/-! # Recognizing regions that carry probability

A region carries a probability on its own observable logic iff its
congruence has price zero for a continuous probability on the full
congruence frame. This is an order test independent of the chosen
presentation. It holds with no finiteness or basis assumptions on X.
-/

open scoped ENNReal
open SigmaCompleteLattice OrderDual
noncomputable section
namespace SigmaValuation
open FiniteLaw
variable {X Y : Type*} [SigmaFrame X] [SigmaFrame Y]
  {A : SigmaSublocale X}

def CarriesProbability (A : SigmaSublocale X) :=
  ∃ ρ : SigmaValuation A.Quotient, ρ.IsProbabilityValuation

/-- Pushing a law on the quotient back to the original logic gives
exactly the laws supported by A. -/
theorem carries_iff_carrier :
    CarriesProbability A ↔ ∃ μ : FiniteLaw X, μ ⊤ = 1 ∧ μ.carrier ≤ A := by
  constructor
  · rintro ⟨ρ,m⟩
    let π := SigmaSublocale.Quotient.mkHom A
    have t : ρ.map π ⊤ = 1 := m.measure_top
    refine ⟨⟨ρ.map π,⟨t.trans_ne ENNReal.one_ne_top⟩⟩,t,carrier_le.mpr fun x y h => ?_⟩
    exact congrArg ρ (SigmaSublocale.Quotient.mk_eq_mk.mpr h)
  rintro ⟨μ,t,c⟩
  exact ⟨μ.val.descend A (carrier_le.mp c),⟨t⟩⟩

theorem carries_iff_full :
    CarriesProbability A ↔ ∃ μ : FiniteLaw X, μ ⊤ = 1 ∧ μ.price A = 1 := by
  rw [carries_iff_carrier]
  exact exists_congr fun μ => and_congr_right fun t => by rw [← full_iff,t]

theorem carries_iff_price :
    CarriesProbability A ↔ ∃ μ : FiniteLaw X, μ.price A ≠ 0 := by
  constructor
  · intro k
    obtain ⟨μ,_,e⟩ := carries_iff_full.mp k
    exact ⟨μ,e.trans_ne one_ne_zero⟩
  rintro ⟨μ,e⟩
  let ν := μ.part A
  let ρ := ν.val.descend A (carrier_le.mp (μ.part_carrier A))
  exact ⟨ρ.normalize,ρ.normalize_probability e⟩

theorem carries_iff_congruence :
    CarriesProbability A ↔
      ∃ ρ : FiniteLaw (SigmaSublocale X)ᵒᵈ,
        ρ.val.IsContinuous ∧ ρ ⊤ = 1 ∧ ρ (toDual A) = 0 := by
  rw [carries_iff_full]
  constructor
  · rintro ⟨μ,t,e⟩
    exact ⟨_,μ.congruence_continuous,μ.congruence_top.trans t,
      by rw [congruence_apply,ofDual_toDual,t,e,tsub_self]⟩
  rintro ⟨ρ,c,t,e⟩
  exact ⟨_,ρ.onClosed_top.trans t,
    by rw [price_of_congruence,ρ.congruence_unique c,e,tsub_zero,onClosed_top,t]⟩

theorem CarriesProbability.mono {B : SigmaSublocale X} (k : CarriesProbability A) (l : A ≤ B) :
    CarriesProbability B := by
  obtain ⟨μ,t,c⟩ := carries_iff_carrier.mp k
  exact carries_iff_carrier.mpr ⟨μ,t,c.trans l⟩

theorem CarriesProbability.map_iff (e : SigmaSublocale X ≃o SigmaSublocale Y) :
    CarriesProbability (e A) ↔ CarriesProbability A := by
  rw [carries_iff_price,carries_iff_price]
  exact ⟨fun ⟨μ,k⟩ => ⟨_,(μ.iso_price e A).trans_ne k⟩,fun ⟨ν,k⟩ => by
    obtain ⟨μ,rfl⟩ := (transportIso e).surjective ν
    exact ⟨μ,(μ.iso_price e A).symm.trans_ne k⟩⟩

theorem carries_of_charge (ρ : SigmaValuation (SigmaSublocale X)) (z : ρ A ≠ 0) (f : ρ A ≠ ∞) :
    CarriesProbability A := by
  let ν : FiniteLaw X := ⟨openCut ρ A,openCut_finite ρ f⟩
  have l : ν.carrier ≤ A := carrier_le.mpr fun x y e =>
    congrArg ρ ((SigmaSublocale.rel_iff_restrictions A x y).mp e)
  apply carries_iff_price.mpr
  refine ⟨ν,?_⟩
  rw [full_iff.mpr l]
  change ρ (A ⊓ SigmaSublocale.openSub ⊤) ≠ 0
  rwa [SigmaSublocale.openSub_top,inf_top_eq]

theorem UniversalExtension.carries_iff_region (k : UniversalExtension X) :
    CarriesProbability A ↔
      ∃ ρ : SigmaValuation (SigmaSublocale X), ρ.IsProbabilityValuation ∧ ρ A = 1 := by
  constructor
  · intro t
    obtain ⟨μ,m,f⟩ := carries_iff_full.mp t
    exact ⟨(k μ).extension,⟨μ.price_top.trans m⟩,f⟩
  rintro ⟨ρ,_,e⟩
  exact carries_of_charge ρ (e.trans_ne one_ne_zero) (e.trans_ne ENNReal.one_ne_top)

end SigmaValuation
end
