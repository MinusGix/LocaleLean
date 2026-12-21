/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.BooleanAtomThreshold
import LocaleLean.Integration.UniformDetection

/-! # The sharp weight threshold for the atom criterion

Below the cofinality of the ordinary null ideal, separation on an
interval is exactly finite-price coverability and absence of positive
atoms. The measure algebra attains the bound with a faithful probability,
a singleton null order and no points at all.
-/

open SigmaSublocale SigmaValuation Random LocaleLean.Integration
open Order Cardinal BoundedJoinIdeal CantorSpace CantorSpace.NullPieces
namespace PartitionCardinal

variable {κ : Cardinal.{0}} {X : Type*} [SigmaFrame X]

theorem WeightLE.intervals (w : WeightLE κ X) (fit : IsFitted X)
    (h : κ < cof StreamNull) : BooleanIntervalsHavePoints X := by
  intro A b p
  obtain ⟨μ,m,e,n,g⟩ := boolean_witness fit b p
  obtain ⟨B,l,k,r⟩ := g.boolean_piece fit n
  obtain ⟨ν,t,f⟩ := (g.mono l).probability fit k
  by_contra z
  refine h.not_ge ((w.quotient B).of_boolean_pointless
    ((IsBoolean.iff_quotient B).mp r) f (fun P a => z ?_))
  exact ⟨_,(comap_le B P).trans (l.trans e),
    ((comapOrderIso B).isAtom_iff P).mpr a |>.of_isAtom_coe_Iic⟩

theorem WeightLE.detection (w : WeightLE κ X) (fit : IsFitted X)
    (h : κ < cof StreamNull) (μ : SigmaValuation X) :
    Function.Injective (trace μ.nullPieces_lower) ↔
      μ.IsSigmaFiniteValuation ∧ ∀ P, IsAtom P → μ.outerSub P = 0 :=
  (μ.nullDetects_iff_injective fit).symm.trans ((w.intervals fit h).detects_iff fit)

theorem WeightLE.recovery (w : WeightLE κ X) (fit : IsFitted X)
    (h : κ < cof StreamNull) (μ : SigmaValuation X)
    {ν : SigmaValuation X} (f : Random.IsFaithful ν) :
    Function.Bijective (trace μ.nullPieces_lower) ↔
      μ.IsSigmaFiniteValuation ∧ ∀ P, IsAtom P → μ.outerSub P = 0 := by
  have t := μ.test_of_iso ((comapOrderIso _).trans (μ.measuredNullInterval f))
  rw [(w.intervals fit h).bijective_iff fit,and_iff_right t]

def PointlessFailure (κ : Cardinal.{0}) : Prop :=
  ∃ (X : Type) (_ : SigmaFrame X) (μ : SigmaValuation X),
    WeightLE κ X ∧ IsRegularσFrame X ∧ IsProbabilityValuation μ ∧ Random.IsFaithful μ ∧
      (∀ A : SigmaSublocale X, ¬ IsAtom A) ∧ μ.CompletionTest ∧
      ¬ Function.Injective (trace μ.nullPieces_lower)

theorem pointless_failure_iff : PointlessFailure κ ↔ cof StreamNull ≤ κ := by
  constructor
  · rintro ⟨X,_,μ,w,r,t,_,a,_,m⟩
    exact le_of_not_gt fun h => m ((w.detection IsRegularσFrame.fitted h μ).mpr
      ⟨inferInstance,fun P p => (a _ p).elim⟩)
  intro k
  have g : ClopenGenerated BooleanCoin.Events := by
    intro x
    obtain ⟨z,h⟩ := BooleanCoin.boolean.exists_isCompl x
    exact ⟨fun _ => ⟨x,z,h⟩,SigmaCompleteLattice.σSup_const _⟩
  let μ := BooleanCoin.law
  have t : μ.CompletionTest :=
    μ.test_of_iso ((comapOrderIso _).trans (μ.measuredNullInterval BooleanCoin.strict))
  refine ⟨BooleanCoin.Events,inferInstance,μ,(BooleanCoin.weight _).mpr k,g.regular,
    ⟨BooleanCoin.total⟩,BooleanCoin.strict,BooleanCoin.no_atoms,t,fun j => ?_⟩
  have d := (μ.nullDetects_iff_injective BooleanCoin.fit).mpr j
  exact BooleanCoin.no_cover (top_unique (d.le BooleanCoin.fit fun _ _ z => _root_.le_sSup z))

end PartitionCardinal
