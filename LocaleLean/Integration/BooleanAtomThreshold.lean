/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.CoinBooleanWeight
import LocaleLean.Integration.DirectedCoins
import LocaleLean.Integration.CoinRegions

/-! # Below cof(N), every nonempty closed Boolean part of a faithful law has a point

A basis descends to every quotient. A closed Boolean part with no
point would admit a measured copy of the random opens, and hence
would need a basis of size at least the null cofinality.
-/

open SigmaCompleteLattice SigmaSublocale Order Cardinal
open SigmaValuation LocaleLean.Integration CantorSpace CantorSpace.NullPieces
variable {X Y : Type*} [SigmaFrame X] [SigmaFrame Y] {ι : Type*} {κ : Cardinal.{0}}

theorem SigmaFrame.IsSigmaBasis.image {b : ι → X} (s : IsSigmaBasis b) (j : X →σ Y)
    (onto : Function.Surjective j) : IsSigmaBasis (j ∘ b) := by
  intro J y k
  obtain ⟨x,rfl⟩ := onto y
  let I : SigmaIdeal X := {
    carrier := {u | j u ∈ J}
    bot_mem := by change j ⊥ ∈ J; rw [j.map_bot]; exact J.bot_mem
    down_closed := fun _ _ l h => J.down_closed (j.monotone l) h
    σSup_mem := fun g h => by
      change j (σSup g) ∈ J
      rw [j.map_σSup]
      exact J.σSup_mem _ h }
  exact s I x (fun i e => k i (j.monotone e))

namespace PartitionCardinal

theorem WeightLE.quotient (w : WeightLE κ X) (A : SigmaSublocale X) :
    WeightLE κ A.Quotient := by
  obtain ⟨ι,b,t,e⟩ := w
  refine ⟨ι,_,t.image (SigmaSublocale.Quotient.mkHom A) ?_,e⟩
  intro y
  induction y using SigmaSublocale.Quotient.inductionOn
  exact ⟨_,rfl⟩

theorem WeightLE.of_boolean_pointless (w : WeightLE κ X)
    (bool : ComplementedLattice X) {μ : SigmaValuation X} [IsProbabilityValuation μ]
    (f : Random.IsFaithful μ) (a : ∀ A : SigmaSublocale X, ¬ IsAtom A) :
    cof StreamNull ≤ κ := by
  have g : ClopenGenerated X := by
    intro x
    obtain ⟨y,k⟩ := bool.exists_isCompl x
    exact ⟨fun _ => ⟨x,y,k⟩,σSup_const _⟩
  obtain ⟨c,_⟩ := (CoinCopy.covers f g.regular a).one ⊥
  obtain ⟨_,_,s,e⟩ := w
  exact (NullPieces.lower_bound c.j c.injective bool s).trans e

theorem WeightLE.boolean_atom (w : WeightLE κ X) (k : κ < cof StreamNull)
    (fit : IsFitted X) {μ : SigmaValuation X} [IsFiniteValuation μ]
    (f : Random.IsFaithful μ) {A : SigmaSublocale X}
    (n : A ≠ ⊥) (c : IsComplemented A) (g : A.IsBoolean) : ∃ P ≤ A, IsAtom P := by
  have h := noRareFactor_of_complemented c
  let _ := Random.conditional_probability μ fit A
    (Random.positive_of_noRareFactor μ fit A f n h)
  have r := Random.conditional_faithful μ fit A f n h
  by_contra bad
  refine k.not_ge ((w.quotient A).of_boolean_pointless
    ((IsBoolean.iff_quotient A).mp g) r (fun P t => ?_))
  exact bad ⟨_,comap_le A P,((comapOrderIso A).isAtom_iff P).mpr t |>.of_isAtom_coe_Iic⟩

/-- The lower bound is attained even for a probability with a single null. -/
theorem boolean_pointless_iff :
    (∃ (X : Type) (_ : SigmaFrame X) (μ : SigmaValuation X), WeightLE κ X ∧
      ComplementedLattice X ∧ IsProbabilityValuation μ ∧ Random.IsFaithful μ ∧
      (∀ A : SigmaSublocale X, ¬ IsAtom A) ∧ Subsingleton ↥μ.nullPieces) ↔
    cof StreamNull ≤ κ := by
  refine ⟨?_,fun k => ⟨BooleanCoin.Events,inferInstance,BooleanCoin.law,
    (BooleanCoin.weight _).mpr k,BooleanCoin.boolean,⟨BooleanCoin.total⟩,BooleanCoin.strict,
    BooleanCoin.no_atoms,BooleanCoin.null_order_trivial⟩⟩
  rintro ⟨X,_,_,w,b,_,f,a,_⟩
  exact w.of_boolean_pointless b f a

end PartitionCardinal
