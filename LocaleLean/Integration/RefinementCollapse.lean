/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.CoinDiagramMarks
import LocaleLean.Integration.BooleanCoin

/-! # Disappearance of null pieces under refinement

Every stage region which becomes empty globally is already empty at
a refinement. We can choose a single refinement for countably many
such claims at arbitrary stages.
-/

open SigmaSublocale
open SigmaCompleteLattice
noncomputable section
namespace SigmaFrame
variable {ι : Type*} [Preorder ι] {X : ι → Type*} [∀ i, SigmaFrame (X i)]
  {Y Z : Type*} [SigmaFrame Y] [SigmaFrame Z]
namespace DirectedUnion
variable (U : DirectedUnion X Y) {i j k : ι}

theorem eventually_bot (A : SigmaSublocale (X i)) :
    pullback (U.inc i) A = ⊥ ↔
      ∃ j, ∃ h : i ≤ j, pullback (U.step h) A = ⊥ := by
  have b : Frame.IsLindelofElem (OrderDual.toDual (⊥ : SigmaSublocale (X i))) :=
    isLindelof_sigmaSublocale_dual
  constructor
  · intro z
    have le : pullback (U.inc i) A ≤ pullback (U.inc i) ⊥ := by rw [z]; exact bot_le
    obtain ⟨j,h,l,e⟩ := (U.later_le b).mp le
    rw [pullback_bot] at e
    exact ⟨j,h,bot_unique e⟩
  rintro ⟨j,h,z⟩
  rw [← U.inc_pullback h,z,pullback_bot]

theorem eventually_bot_family {α : Type*} [Countable α] (a : α → ι)
    (A : ∀ x, SigmaSublocale (X (a x))) (d : ∀ x, pullback (U.inc (a x)) (A x) = ⊥) :
    ∃ j, ∃ h : ∀ x, a x ≤ j, ∀ x, pullback (U.step (h x)) (A x) = ⊥ := by
  choose b p k using fun x => (U.eventually_bot (A x)).mp (d x)
  obtain ⟨i,_⟩ := U.one ⊥
  obtain ⟨j,_,r⟩ := U.upper_family b i
  refine ⟨j,fun x => (p x).trans (r x),fun x => ?_⟩
  rw [← U.step_pull (p x) (r x),k,pullback_bot]

end DirectedUnion
end SigmaFrame
end

open SigmaValuation LocaleLean.Integration SigmaSublocale
noncomputable section
namespace CantorSpace.BooleanCoin
open NullPieces NoAlarm

theorem regular : IsRegularσFrame Events := by
  apply ClopenGenerated.regular
  intro x
  obtain ⟨z,h⟩ := boolean.exists_isCompl x
  exact ⟨fun _ => ⟨x,z,h⟩,SigmaCompleteLattice.σSup_const _⟩

theorem covers : CoinCopy.Covers law :=
  CoinCopy.covers_iff.mpr ⟨⟨total⟩,strict,regular,no_atoms⟩

/-- Global exact information can collapse to a singleton. -/
theorem collapse : Subsingleton (CoinCopy.Eventual law) :=
  ⟨fun p q => by
    apply covers.exact.symm.injective
    exact Subtype.ext (null_order_trivial.allEq _ _)⟩

/-- The very same transition data yield a nontrivial inverse limit. -/
theorem survives : Nontrivial (CoinCopy.Compatible law) := by
  refine ⟨_,_,fun k : covers.regions ⊤ = covers.regions ⊥ => ?_⟩
  have eq := congrArg law.outerSub (covers.regions.injective k)
  rw [law.outerSub_top,total,law.outerSub_bot] at eq
  exact one_ne_zero eq

theorem simultaneous {α : Type*} [Countable α] (a : α → CoinCopy law) (p : α → Piece) :
    ∃ d, ∃ h : ∀ x, a x ≤ d, ∀ x,
      pullback (CoinCopy.transition (h x)) (p x).val = ⊥ := by
  refine covers.system.eventually_bot_family a (fun x => (p x).val) ?_
  intro x
  apply (null_iff _).mp
  exact le_bot_iff.mp ((SigmaFrame.DirectedUnion.pullback_price_le _
    (a x).price (p x).val).trans_eq (p x).property)

theorem remove {α : Type*} [Countable α] (p : α → Piece) :
    ∃ g : RandomOpens →σ RandomOpens, Function.Injective g ∧
      (∀ x, randomValuation (g x) = randomValuation x) ∧
      ∀ x, pullback g (p x).val = ⊥ := by
  obtain ⟨c,_,_⟩ := covers.one ⊥
  let q : Option α → Piece := fun o => o.elim ⟨⊥,randomValuation.outerSub_bot⟩ p
  obtain ⟨d,h,t⟩ := simultaneous (fun _ => c) q
  exact ⟨_,CoinCopy.transition_injective (h none),CoinCopy.transition_price (h none),
    fun x => t (some x)⟩

end CantorSpace.BooleanCoin
end
