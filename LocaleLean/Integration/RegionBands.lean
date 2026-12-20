/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.BandMass
import LocaleLean.Integration.ProbabilityLogic

/-! # The map from regions to bands

A region selects the finite laws carried by it. This map preserves
arbitrary meets and finite joins. On opens it preserves countable
joins as well. Its value on any region evaluated at a law gives the
Boolean price, whether or not that law extends.
-/

open scoped ENNReal
open SigmaCompleteLattice
noncomputable section
namespace SigmaValuation.FiniteLaw
variable {X : Type*} [SigmaFrame X]
  {μ ν ρ τ : FiniteLaw X} {A B : SigmaSublocale X}
open SigmaSublocale (openSub closedSub openSub_bot openSub_top openSub_inf)
namespace Band
variable {U V : Band X}

theorem carrier_generated {H : Set (FiniteLaw X)} (h : μ ∈ band H)
    (l : ∀ ν ∈ H, ν.carrier ≤ A) : μ.carrier ≤ A := by
  obtain ⟨f,k,s⟩ := band_series.mp h
  rw [s.carrier_eq]
  apply iSup_le
  intro i
  rcases k i with z|⟨ν,a,t⟩
  · rw [z]
    exact carrier_le.mpr fun _ _ _ => rfl
  exact (carrier_mono t.le).trans (l ν a)

def ofRegion (A : SigmaSublocale X) : Band X where
  carrier := {μ | μ.carrier ≤ A}
  closed := Set.Subset.antisymm (fun _ k => carrier_generated k (fun _ a => a)) (le_band _)

theorem mem_region : μ ∈ ofRegion A ↔ μ.carrier ≤ A := Iff.rfl

theorem restrict_region (μ : FiniteLaw X) (A : SigmaSublocale X) :
    (ofRegion A).restrictLaw μ = μ.part A := by
  apply eq_of_forall_le_iff
  intro ν
  rw [le_restrictLaw,mem_region,le_part]

@[simp] theorem region_price (μ : FiniteLaw X) (A : SigmaSublocale X) :
    μ.bandLaw (ofRegion A) = μ.price A := by
  rw [bandLaw_apply,restrict_region,price]

theorem mem_region_compl : μ ∈ (ofRegion A)ᶜ ↔ μ.price A = 0 := by
  rw [← bandLaw_zero,region_price]

theorem le_iff_mass : U ≤ V ↔ ∀ μ : FiniteLaw X, μ.bandLaw U ≤ μ.bandLaw V := by
  refine ⟨fun h μ => μ.bandLaw.mono h,fun h μ k => bandLaw_full.mp ?_⟩
  exact le_antisymm ((μ.bandLaw.mono le_top).trans_eq (bandLaw_top _))
    ((bandLaw_full.mpr k).ge.trans (h μ))

theorem ext_mass (h : ∀ μ : FiniteLaw X, μ.bandLaw U = μ.bandLaw V) : U = V :=
  le_antisymm (le_iff_mass.mpr fun μ => (h μ).le) (le_iff_mass.mpr fun μ => (h μ).ge)

theorem region_sInf (S : Set (SigmaSublocale X)) :
    ofRegion (sInf S) = sInf (ofRegion '' S) := by
  apply SetLike.ext
  intro μ
  rw [mem_region,le_sInf_iff,← single_le,le_sInf_iff]
  simp only [Set.forall_mem_image,single_le,mem_region]

theorem region_inf (A B : SigmaSublocale X) :
    ofRegion (A ⊓ B) = ofRegion A ⊓ ofRegion B := by
  apply SetLike.ext
  intro μ
  rw [mem_inf,mem_region,mem_region,mem_region,le_inf_iff]

theorem region_sup (A B : SigmaSublocale X) :
    ofRegion (A ⊔ B) = ofRegion A ⊔ ofRegion B := by
  apply ext_mass
  intro μ
  apply (ENNReal.add_left_inj (μ.price_ne_top (A ⊓ B))).mp
  rw [region_price,← price_modular,← region_price,← region_price,← region_price,
    region_inf,μ.bandLaw.val.modular]

theorem region_map : Order.IsCoframeMap (ofRegion (X := X)) where
  map_bot := ext_mass fun μ => by simp
  map_sup := region_sup
  map_sInf := region_sInf

theorem region_σSup (f : ℕ → X) :
    ofRegion (openSub (σSup f)) = σSup (fun i => ofRegion (openSub (f i))) := by
  apply compl_injective
  apply SetLike.ext
  intro μ
  rw [mem_region_compl,← bandLaw_zero,price_open,μ.val.zero_σSup,μ.bandLaw.val.zero_σSup]
  simp only [region_price,price_open]

def observations (X : Type*) [SigmaFrame X] : X →σ Band X where
  toFun x := ofRegion (openSub x)
  map_bot' := by rw [openSub_bot,region_map.map_bot]
  map_top' := by rw [openSub_top,region_map.map_top]
  map_inf' x y := by rw [openSub_inf,region_inf]
  map_σSup' := region_σSup

@[simp] theorem observation_apply (x : X) : observations X x = ofRegion (openSub x) := rfl

@[simp] theorem observation_price (μ : FiniteLaw X) (x : X) :
    μ.bandLaw (observations X x) = μ x := by simp

end Band
end SigmaValuation.FiniteLaw
end
