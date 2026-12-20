/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.ChangeOfBase
import LocaleLean.Integration.CoframeDescent
import LocaleLean.Integration.SmallerMarkings

/-! # Joint classification of the marking and the numerical quotes

Every valid marking is compatible with every σ-probability on the
given target for which only the top element has price one.
-/

open scoped ENNReal
open Order SigmaValuation SigmaSublocale LocaleLean.Integration
noncomputable section
namespace CantorSpace.NullPieces
open NoAlarm
local notation "X" => RandomOpens
local notation "L" => SigmaSublocale RandomOpens
local notation "μ" => randomValuation
local notation "p" => randomValuation.outerSub
namespace Separation
variable {R S T U V : SigmaSublocale RandomOpens}
open IntervalWitness UpperRecovery
local notation "P" => randomValuation.nullAbove
local notation "Q" => randomValuation.exactAbove
local notation "faith" => randomValuation_faithful
local notation "fit" => random_fitted
local notation "gen" => random_clopen_cover
local notation "basis" => random_basis
open Quotients
variable {M : Type*} [Coframe M] {D E H : Set (Clopen M)}
open FiniteLaw
variable {π : M → ℝ≥0∞} (e : Set.Icc T ⊤ ≃o M)
local notation "q" => quotient (le_top (a := T)) e
local notation "m" => coframe (le_top (a := T)) e

def AdmissiblePrice (π : M → ℝ≥0∞) : Prop :=
  (∃ ρ : RegionLaw M, ∀ x, ρ x = π x) ∧ π ⊤ = 1 ∧ ∀ x, π x = 1 → x = ⊤

def PricedMarking (D : Set (Clopen M)) (π : M → ℝ≥0∞) : Prop :=
  ∃ T : L, p T = 0 ∧ ∃ y : Set.Icc T ⊤ ≃o M,
    decisions y = D ∧ ∀ x, p (y.symm x).val = π x

theorem allowed_price (k : p T = 0) :
    AdmissiblePrice (fun x => p (e.symm x).val) := by
  have z : VanishesOn q reference := by
    intro A t
    rw [cost]
    exact le_zero_iff.mp (((μ).outerSub_mono ((upper_kill e _).mp t)).trans_eq k)
  have v (x : M) : q (e.symm x).val = x := at_base e
  have o := onto le_top e
  have s : μ ⊤ = 1 := IsProbabilityValuation.measure_top
  refine ⟨⟨RegionLaw.descend (m) o (universal _) z,fun x => ?_⟩,?_,fun x l => ?_⟩
  · have d := RegionLaw.descend_map (m) o (universal _) z (e.symm x).val
    rwa [v,cost] at d
  · have j := ((m).reflects_top (upper_support e
      ((Random.null_iff_rare μ fit faith _).mp k)) _).mp (v ⊤)
    exact (congrArg (μ).outerSub j).trans ((μ).outerSub_top.trans
      IsProbabilityValuation.measure_top)
  · have d := full_iff.mp (((cost _).trans l).trans s.symm)
    have u := top_unique (((carrier_top reference).mpr faithful).ge.trans d)
    exact (v x).symm.trans ((congrArg q u).trans (m).map_top)

theorem calibrate (r : IsRare T) (h : AdmissiblePrice π) :
    ∃ f : X ≃o X, ∀ Z, p (f.sublocales Z) = π (q Z) := by
  obtain ⟨⟨ρ,l⟩,o,d⟩ := h
  let ν := RegionLaw.restrict (m) ρ
  have eq (Z) : ν.price Z = π (q Z) :=
    (RegionLaw.price_eq (m) ρ (complemented_ccc faithful) (universal ν) Z).trans (l _)
  have a : ν ⊤ = 1 := (RegionLaw.restrict_top (m) ρ).trans ((l _).trans o)
  have k : Random.IsFaithful ν.val := (carrier_top _).mp
    (((m).reflects_top (upper_support e r) _).mp (d _ ((eq _).symm.trans
      ((carrier_price ν).trans a))))
  obtain ⟨f,j⟩ := ClopenCuts.classification k faith
    (a.trans IsProbabilityValuation.measure_top.symm) no_atoms no_atoms basis basis gen gen
  let u := IsCoframeMap.of_iso f.sublocales
  have w : reference.transport u = ν := by
    ext x
    rw [transport_apply,f.sublocales_open,price_open]
    exact (j x).symm
  exact ⟨f,fun Z => (cost _).symm.trans ((reference.transport_price u _).symm.trans
    (by rw [w]; exact eq Z))⟩

theorem priced_iff : PricedMarking D π ↔ D ∈ Markings L M ∧ AdmissiblePrice π := by
  constructor
  · rintro ⟨A,k,y,rfl,t⟩
    refine ⟨⟨_,(Random.null_iff_rare μ fit faith _).mp k,y,rfl⟩,?_⟩
    rw [← funext t]
    exact allowed_price y k
  rintro ⟨⟨A,r,y,rfl⟩,k⟩
  obtain ⟨f,j⟩ := calibrate y r k
  refine ⟨f.sublocales A,(Random.null_iff_rare μ fit faith _).mpr
    ((IsRare.map_iff _ _).mpr r),changeBase y f.sublocales,decisions_changeBase _ _,fun x => ?_⟩
  have t := j (y.symm x).val
  rw [at_base] at t
  exact t

end Separation
end CantorSpace.NullPieces
end
