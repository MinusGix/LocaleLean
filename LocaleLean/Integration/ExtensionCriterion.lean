/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.IncomingIsomorphisms
import LocaleLean.Integration.UpperExtensionTests
import LocaleLean.Integration.WholeBoundaries

/-! # The sharp extension criterion for null and exact superset orders

A null base T contains no whole nonempty boundary iff every incoming
isomorphism of the exact null superset orders extends uniquely to a
coframe endomorphism of the ambient lattice. The same equivalence
holds for the null superset orders.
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

def nullIso (z : p U = 0) (w : p T = 0) :=
  nullIntervals μ μ faith gen no_atoms basis faith gen no_atoms basis z w

def exactIso (z : p U = 0) (w : p T = 0) :=
  exactIntervals μ μ faith gen no_atoms basis faith gen no_atoms basis z w

def Extends (e : Set.Icc U ⊤ ≃o Set.Icc T ⊤) (F : L → L) :=
  IsCoframeMap F ∧ ∀ x : Set.Icc U ⊤, F x.val = (e x).val

def ExtendsNull (i : P U ≃o ↥(P T)) (F : L → L) :=
  IsCoframeMap F ∧ ∀ x : P U, F x.val.val = (i x).val.val

def ExtendsExact (i : Q U ≃o ↥(Q T)) (F : L → L) :=
  IsCoframeMap F ∧ ∀ x : Q U, F x.val.val.val = (i x).val.val.val

variable (z : (randomValuation.outerSub U) = 0) (w : (randomValuation.outerSub T) = 0)
  {F : SigmaSublocale RandomOpens → SigmaSublocale RandomOpens}

theorem extends_null (i : P U ≃o ↥(P T)) : ExtendsNull i F ↔ Extends (nullIso z w i) F := by
  have k := nullIntervals_apply μ μ faith gen no_atoms basis faith gen no_atoms basis z w i
  constructor
  · rintro ⟨m,h⟩
    refine ⟨m,agrees_all μ μ fit fit faith faith
      ((μ).nullDetects_of_cover random_basis.generated all_null_join_top) z w _ m ?_⟩
    intro x n
    let u : P U := ⟨⟨_,n⟩,x.property.1⟩
    exact (h u).trans (k u).symm
  exact fun h => ⟨h.1,fun x => (h.2 ⟨_,x.property,le_top⟩).trans (k x)⟩

theorem extends_exact (i : Q U ≃o ↥(Q T)) : ExtendsExact i F ↔ Extends (exactIso z w i) F := by
  have k := exactIntervals_apply μ μ faith gen no_atoms basis faith gen no_atoms basis z w i
  constructor
  · rintro ⟨m,h⟩
    refine ⟨m,agrees_all μ μ fit fit faith faith
      ((μ).nullDetects_of_cover random_basis.generated all_null_join_top) z w _ m
        (agrees_null μ fit _ m ?_)⟩
    intro x n g
    let u : Q U := ⟨⟨⟨_,n⟩,g⟩,x.property.1⟩
    exact (h u).trans (k u).symm
  exact fun h => ⟨h.1,fun x => (h.2 ⟨_,x.property,le_top⟩).trans (k x)⟩

theorem extension_iff (t : T.NoGDeltaPart) (e : Set.Icc U ⊤ ≃o Set.Icc T ⊤) :
    Extends e F ↔ Lifts e F :=
  ⟨fun h => lifts_of_agreement e h.1 h.2,fun h => ⟨h.1,agrees e (basis_regions X)
    (basis_regions X) isLindelof_sigmaSublocale_dual isLindelof_sigmaSublocale_dual
    (fun Y l a => t Y l ((tests_top fit _).mp a)) h⟩⟩

theorem extension (h : T ∈ withoutMeets Bool L) (e : Set.Icc U ⊤ ≃o Set.Icc T ⊤) :
    ∃! F, Extends e F :=
  (existsUnique_congr fun _ => extension_iff (no_exact_of_noBoundary basis fit
    (rare_of_withoutMeets h) (noBoundary_of_withoutMeets h)) e).mpr (all_incoming h e)

theorem null_criterion (w : p T = 0) :
    (∀ A, p A = 0 → ∀ i : P A ≃o ↥(P T), ∃! F, ExtendsNull i F) ↔
      T ∈ withoutMeets Bool L := by
  refine ⟨fun h => (incoming_iff w).mp ?_,fun k A a i =>
    (existsUnique_congr fun _ => extends_null a w i).mpr (extension k _)⟩
  intro A a e _
  obtain ⟨i,rfl⟩ := (nullIso a w).surjective e
  obtain ⟨F,t,_⟩ := h A a i
  have m := (extends_null a w i).mp t
  exact ⟨_,lifts_of_agreement _ m.1 m.2⟩

theorem exact_criterion (w : p T = 0) :
    (∀ A, p A = 0 → ∀ i : Q A ≃o ↥(Q T), ∃! F, ExtendsExact i F) ↔
      T ∈ withoutMeets Bool L := by
  refine ⟨fun h => (incoming_iff w).mp ?_,fun k A a i =>
    (existsUnique_congr fun _ => extends_exact a w i).mpr (extension k _)⟩
  intro A a e _
  obtain ⟨i,rfl⟩ := (exactIso a w).surjective e
  obtain ⟨F,t,_⟩ := h A a i
  have m := (extends_exact a w i).mp t
  exact ⟨_,lifts_of_agreement _ m.1 m.2⟩

end Separation
end CantorSpace.NullPieces
end
