/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.StageOrders
import LocaleLean.Integration.UnionExact

/-! # Recovering both orders of exceptions from a directed system

Use eventual comparison for exact exceptions, followed by countable
filter completion for all null pieces in a fitted presentation.
-/

open SigmaValuation Order
open SigmaSublocale
open SigmaCompleteLattice
noncomputable section
namespace SigmaFrame
variable {ι : Type*} [Preorder ι] {X : ι → Type*} [∀ i, SigmaFrame (X i)]
  {Y Z : Type*} [SigmaFrame Y] [SigmaFrame Z]
namespace DirectedUnion
variable (U : DirectedUnion X Y) {i j k : ι}

variable {μ : SigmaValuation Y} {f : ∀ i, SigmaValuation (X i)}
  (q : ∀ i x, μ (U.inc i x) = f i x)

def exactStep (i j : ι) (h : i ≤ j) : ↥(f i).exactPieces → ↥(f j).exactPieces :=
  pullExact (U.step h) (U.step_price q h)

def exactOrder : ↥μ.exactPieces ≃o
    StageOrder (P := fun i => ↥(f i).exactPieces) (U.exactStep q) :=
  StageOrder.iso _ (fun a => pullExact (U.inc a.1) (q a.1) a.2)
    (fun A => by
      obtain ⟨i,B,e⟩ := U.exact_onto q A
      exact ⟨⟨i,B⟩,e⟩)
    (fun a b => U.exact_le_iff q a.2 b.2)

theorem exactOrder_apply (A : (f i).exactPieces) :
    U.exactOrder q (pullExact (U.inc i) (q i) A) =
      StageOrder.atStage (P := fun i => ↥(f i).exactPieces) (U.exactStep q) i A :=
  Subtype.ext (Set.ext fun b => U.exact_le_iff q b.2 A)

def nullOrder (fit : IsFitted Y) : ↥μ.nullPieces ≃o
    SigmaFilter (StageOrder (P := fun i => ↥(f i).exactPieces) (U.exactStep q)) :=
  (μ.exactReconstruction fit).trans (SigmaFilter.congr (U.exactOrder q))

/-- A test for the null element represented by a filter of equivalence classes. -/
theorem mem_nullOrder (fit : IsFitted Y) (N : μ.nullPieces) (A : (f i).exactPieces) :
    StageOrder.atStage (P := fun i => ↥(f i).exactPieces) (U.exactStep q) i A ∈
      (U.nullOrder q fit N).val ↔ N.val ≤ pullback (U.inc i) A.val.val := by
  rw [← U.exactOrder_apply]
  change (U.exactOrder q).symm (U.exactOrder q _) ∈ (μ.exactReconstruction fit N).val ↔ _
  rw [OrderIso.symm_apply_apply]
  exact μ.mem_exactReconstruction fit N _

end DirectedUnion
end SigmaFrame
end
