/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.AvoidedIsomorphisms
import LocaleLean.Integration.MarkedExtensions

/-! # Recognition from exact null supersets alone -/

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

theorem interval_recognition {M : Type*} [CompleteLattice M] (l : U ≤ V)
    (e : Set.Icc U V ≃o M) :
    (∃ T ∈ withoutMeets Bool L, Nonempty (Set.Icc T ⊤ ≃o M)) ↔
      Nonempty (ComplementedOrder L ≃o ComplementedOrder M) := by
  have d := basis_regions X
  have j := @isLindelof_sigmaSublocale_dual X _
  have w := hitTests_regions basis
  simp only [FiniteLaw.withoutPairs_iff gen basis faithful,and_assoc]
  exact IntervalWitness.recognize l e d j w d j w

theorem recognize_exact (z : p T = 0) :
    (∃ A ∈ withoutMeets Bool L, Nonempty (Q A ≃o ↥(Q T))) ↔
      Nonempty (ComplementedOrder L ≃o
        ComplementedOrder (BoundedJoinIdeal (SigmaFilter (Q T)))) := by
  let e := filters μ gen no_atoms basis z
  rw [← interval_recognition le_top e]
  apply exists_congr
  intro A
  refine and_congr_right fun k => ?_
  have u : p A = 0 := RegularAvoidance.withoutMeets_null faith gen Bool k
  constructor
  · rintro ⟨i⟩
    exact ⟨(exactIso u z i).trans e⟩
  rintro ⟨i⟩
  exact ⟨(exactIso u z).symm (i.trans e.symm)⟩

/-- The entire bijection of isomorphism sets, for two bases with no
nonzero exact parts. -/
def outsideExact (m : U.NoGDeltaPart) (n : T.NoGDeltaPart) :
    (Q U ≃o ↥(Q T)) ≃ (↥(avoided U) ≃o ↥(avoided T)) :=
  (exactIso (m.null faith fit) (n.null faith fit)).trans
    (FiniteLaw.outsideEquiv gen basis faithful m gen basis faithful n)

theorem injective_iff {F : SigmaSublocale RandomOpens → SigmaSublocale RandomOpens}
    (t : T.NoGDeltaPart) {e : Set.Icc U ⊤ ≃o Set.Icc T ⊤} (h : Lifts e F) :
    Function.Injective F ↔ U.NoGDeltaPart := by
  rw [← FiniteLaw.no_test_iff fit] at t ⊢
  exact ⟨noTest_source e t h,fun k =>
    IntervalWitness.injective e (basis_regions X) k h countableMeets_bot⟩

theorem injective_exact_iff {F : SigmaSublocale RandomOpens → SigmaSublocale RandomOpens}
    (z : p U = 0) (t : T.NoGDeltaPart) {i : Q U ≃o ↥(Q T)} (h : ExtendsExact i F) :
    Function.Injective F ↔ U.NoGDeltaPart :=
  injective_iff t ((extension_iff t _).mp ((extends_exact z (t.null faith fit) i).mp h))

end Separation
end CantorSpace.NullPieces
end
