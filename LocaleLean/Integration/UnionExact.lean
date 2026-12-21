/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.UnionPullbackPrices
import LocaleLean.Integration.IntrinsicGDelta
import LocaleLean.SigmaSublocale.CoframeMaps

/-! # Exact exceptions in countably directed unions

Pullbacks can collapse exceptions. A global exception comes from an
exception at some stage. Every genuine inclusion holds after a single
further transition. No separation hypothesis is needed.
-/

namespace SigmaSublocale
variable {D E : Type*} [SigmaFrame D] [SigmaFrame E]

theorem pull_gdelta_eq (g : D →σ E) (x : ℕ → D) :
    pullback g (iInf fun n => openSub (x n)) = iInf fun n => openSub (g (x n)) := by
  have u (Z : ℕ → SigmaSublocale D) : iInf Z = ⨅ i, Z i := iInf_eq_sInf Z
  have v (Z : ℕ → SigmaSublocale E) : iInf Z = ⨅ i, Z i := iInf_eq_sInf Z
  simp only [u,v,(coframe_pullback g).map_iInf,pullback_openSub]

theorem IsGDelta.pullback (g : D →σ E) {A : SigmaSublocale D} (a : IsGDelta A) :
    IsGDelta (SigmaSublocale.pullback g A) := by
  obtain ⟨x,rfl⟩ := a
  exact ⟨_,pull_gdelta_eq _ _⟩

end SigmaSublocale

namespace SigmaValuation
variable {D E : Type*} [SigmaFrame D] [SigmaFrame E]
  {ρ : SigmaValuation D} {ν : SigmaValuation E}

def pullExact (g : D →σ E) (e : ∀ x, ν (g x) = ρ x) :
    ↥ρ.exactPieces →o ↥ν.exactPieces where
  toFun p := ⟨⟨_,le_bot_iff.mp ((SigmaFrame.DirectedUnion.pullback_price_le g e p.val.val).trans_eq
    p.val.property)⟩,SigmaSublocale.IsGDelta.pullback g p.property⟩
  monotone' _ _ h := (SigmaSublocale.coframe_pullback g).mono h

end SigmaValuation

open SigmaValuation
open SigmaSublocale
open SigmaCompleteLattice
noncomputable section
namespace SigmaFrame
variable {ι : Type*} [Preorder ι] {X : ι → Type*} [∀ i, SigmaFrame (X i)]
  {Y Z : Type*} [SigmaFrame Y] [SigmaFrame Z]
namespace DirectedUnion
variable (U : DirectedUnion X Y) {i j k : ι}

theorem gdelta_onto {A : SigmaSublocale Y} (a : IsGDelta A) :
    ∃ i, ∃ B : SigmaSublocale (X i), IsGDelta B ∧ pullback (U.inc i) B = A := by
  obtain ⟨v,rfl⟩ := a
  obtain ⟨i,x,e⟩ := U.sequence v
  exact ⟨i,_,⟨x,rfl⟩,(pull_gdelta_eq _ _).trans (congrArg SigmaSublocale.iInf (funext fun n =>
    congrArg openSub (e n)))⟩

variable {μ : SigmaValuation Y} {f : ∀ i, SigmaValuation (X i)}
  (q : ∀ i x, μ (U.inc i x) = f i x)

theorem exact_onto (A : μ.exactPieces) :
    ∃ i, ∃ B : (f i).exactPieces, pullExact (U.inc i) (q i) B = A := by
  obtain ⟨i,C,c,t⟩ := U.gdelta_onto A.property
  obtain ⟨j,h,e⟩ := U.pull_price_min q C
  have n : (f j).outerSub (pullback (U.step h) C) = 0 :=
    (e j le_rfl).trans ((congrArg μ.outerSub t).trans A.val.property)
  exact ⟨j,⟨⟨_,n⟩,c.pullback _⟩,Subtype.ext (Subtype.ext ((U.inc_pullback h C).trans t))⟩

theorem exact_le_iff (A : (f i).exactPieces) (B : (f j).exactPieces) :
    pullExact (U.inc i) (q i) A ≤ pullExact (U.inc j) (q j) B ↔
      ∃ k, ∃ r : i ≤ k, ∃ s : j ≤ k, pullExact (U.step r) (U.step_price q r) A ≤
        pullExact (U.step s) (U.step_price q s) B :=
  U.later_le (IsGDelta.dual_lindelof B.property)

end DirectedUnion
end SigmaFrame
end
