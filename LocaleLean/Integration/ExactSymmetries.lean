/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.ExactCompletion
import LocaleLean.Integration.TwoSymmetries

/-! # Functorial action of exact order isomorphisms

The action on the completion uses only direct images of filters
and ideals. Intertwining on exact exceptions suffices to intertwine
the complete lattice actions.
-/

noncomputable section
namespace Order
variable {P Q : Type*} [PartialOrder P] [PartialOrder Q]

theorem BoundedJoinIdeal.congr_principal (e : P ≃o Q) (p : P) :
    congr e (principal p) = principal (e p) :=
  Subtype.ext (Set.ext fun _ => e.symm_apply_le)

namespace ExactCompletion

def congr (e : P ≃o Q) : ExactCompletion P ≃o ExactCompletion Q :=
  BoundedJoinIdeal.congr (SigmaFilter.congr e)

theorem congr_principal (e : P ≃o Q) (p : P) :
    congr e (principal p) = principal (e p) := by
  rw [congr,principal,principal,BoundedJoinIdeal.congr_principal,SigmaFilter.congr_principal]

end ExactCompletion
end Order
end

open Order SigmaValuation SigmaSublocale SigmaCompleteLattice LocaleLean.Integration
noncomputable section
namespace CantorSpace.NullPieces
open NoAlarm Toggle
local notation "X" => RandomOpens
local notation "L" => SigmaSublocale X
local notation "μ" => randomValuation
namespace Coordinates
local notation "Ω" => (ℕ → Bool)
local notation "W" => ExactCompletion Exact

/-- Restrict an ambient symmetry to the exact exceptions. -/
def onTests (f : L ≃o L) : Exact ≃o Exact :=
  ((μ).exactBasis random_fitted).restrict ((μ).exactBasis random_fitted) (restrict f)

theorem test_value (f : L ≃o L) (q : Exact) : (onTests f q).val.val = f q.val.val := rfl

/-- Express the action of a permutation of exact tests in ambient coordinates. -/
def fromTests (s : Exact ≃o Exact) : L ≃o L :=
  fromExact.trans ((ExactCompletion.congr s).trans fromExact.symm)

theorem region_value (s : Exact ≃o Exact) (q : Exact) :
    fromTests s q.val.val = (s q).val.val := by
  rw [fromTests,OrderIso.trans_apply,OrderIso.trans_apply,fromExact_principal,
    ExactCompletion.congr_principal,← fromExact_principal,fromExact.symm_apply_apply]

theorem tests_ext {f g : L ≃o L} (e : ∀ q : Exact, f q.val.val = g q.val.val) : f = g :=
  OrderIso.ext ((IsCoframeMap.of_iso f).ext_exact random_fitted cheapCovers random_basis
    (IsCoframeMap.of_iso g) e)

theorem from_on (f : L ≃o L) : fromTests (onTests f) = f :=
  tests_ext (fun q => region_value _ q)

theorem on_from (s : Exact ≃o Exact) : onTests (fromTests s) = s :=
  OrderIso.ext (funext fun q => Subtype.ext (Subtype.ext (region_value _ q)))

theorem intertwine (f : L ≃o L) (x : L) :
    ExactCompletion.congr (onTests f) (fromExact x) = fromExact (f x) := by
  apply fromExact.symm.injective
  rw [fromExact.symm_apply_apply]
  exact DFunLike.congr_fun (from_on f) x

theorem commutes {s : Exact ≃o Exact} {f : L ≃o L}
    (h : ∀ q, onTests f (s q) = s (onTests f q)) (x : L) :
    f (fromTests s x) = fromTests s (f x) := by
  have k : (fromTests s).trans f = f.trans (fromTests s) := by
    apply tests_ext
    intro q
    rw [OrderIso.trans_apply,OrderIso.trans_apply,region_value,← test_value f q,region_value,
      ← test_value,h]
  exact DFunLike.congr_fun k x

end Coordinates
end CantorSpace.NullPieces
end
