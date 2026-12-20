/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.RegionBands
import LocaleLean.Integration.SublawLifting

/-! # Tracing a continuous law on bands back to the σ-frame

The complement of the band of a region defines a frame map from
congruences to bands. The uniqueness theorem for continuous laws on
congruences identifies every region price from the observable prices.
-/

open scoped ENNReal
open SigmaCompleteLattice
noncomputable section
namespace SigmaValuation.FiniteLaw
variable {X : Type*} [SigmaFrame X]
  {μ ν ρ τ : FiniteLaw X} {A B : SigmaSublocale X}
open OrderDual
open SigmaSublocale (openSub closedSub)
namespace Band

local notation "D" => (SigmaSublocale X)ᵒᵈ

def ofCongruence (X : Type*) [SigmaFrame X] : (SigmaSublocale X)ᵒᵈ →σ Band X where
  toFun a := (ofRegion (ofDual a))ᶜ
  map_bot' := by change (ofRegion (⊤ : SigmaSublocale X))ᶜ = ⊥; rw [region_map.map_top,compl_top]
  map_top' := by change (ofRegion (⊥ : SigmaSublocale X))ᶜ = ⊤; rw [region_map.map_bot,compl_bot]
  map_inf' a b := by
    change (ofRegion (ofDual a ⊔ ofDual b))ᶜ = _
    rw [region_sup,compl_sup]
  map_σSup' f := by
    change (ofRegion (⨅ n, ofDual (f n)))ᶜ = ⨆ n, (ofRegion (ofDual (f n)))ᶜ
    rw [region_map.map_iInf,compl_iInf]

theorem ofCongruence_sSup (S : Set D) :
    ofCongruence X (sSup S) = sSup (ofCongruence X '' S) := by
  rw [sSup_eq_iSup',sSup_image,iSup_subtype']
  change (ofRegion (⨅ i : S, ofDual i.val))ᶜ = ⨆ i : S, (ofRegion (ofDual i.val))ᶜ
  rw [region_map.map_iInf,compl_iInf]

theorem ofCongruence_closed (x : X) :
    ofCongruence X (toDual (closedSub x)) = observations X x :=
  (region_map.isCompl (closedSub_isCompl_openSub x)).compl_eq

variable {θ : FiniteLaw (Band X)}

theorem sub_compl (θ : FiniteLaw (Band X)) (U : Band X) :
    θ ⊤ - θ Uᶜ = θ U := by
  have e : θ U + θ Uᶜ = θ ⊤ := by
    rw [θ.val.modular,sup_compl_eq_top,inf_compl_eq_bot,bot,add_zero]
  exact e ▸ ENNReal.add_sub_cancel_right (θ.ne_top _)

theorem onClosed_bands (θ : FiniteLaw (Band X)) :
    (θ.pushAlong (ofCongruence X)).onClosed = θ.pushAlong (observations X) := by
  ext x
  rw [onClosed_apply,pushAlong_apply,ofCongruence_closed,pushAlong_apply]

theorem trace_continuous (c : θ.val.IsContinuous) :
    (θ.pushAlong (ofCongruence X)).val.IsContinuous := by
  intro S d n
  have e := c _ (d.mono_comp (ofCongruence X).monotone) (n.image (ofCongruence X))
  rw [iSup_image] at e
  change θ.pushAlong (ofCongruence X) (sSup S) =
    ⨆ a ∈ S, θ.pushAlong (ofCongruence X) a
  rw [pushAlong_apply,ofCongruence_sSup,e]
  exact iSup_congr fun a => iSup_congr fun _ => (pushAlong_apply _ _ _).symm

theorem trace_region (c : θ.val.IsContinuous) (A : SigmaSublocale X) :
    (θ.pushAlong (observations X)).price A = θ (ofRegion A) := by
  rw [price_of_congruence,pushAlong_top,← onClosed_bands,
    congruence_unique _ (trace_continuous c),pushAlong_apply]
  exact sub_compl _ _

@[simp] theorem trace_bandLaw (μ : FiniteLaw X) :
    μ.bandLaw.pushAlong (observations X) = μ := by
  ext x
  rw [pushAlong_apply,observation_price]

end Band
end SigmaValuation.FiniteLaw
end
