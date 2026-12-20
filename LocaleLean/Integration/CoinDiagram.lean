/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.DirectedCoins
import LocaleLean.Integration.ExceptionLimit
import LocaleLean.Integration.ExactCompletion
import LocaleLean.Integration.SectionComparison

/-! # Reconstruction from a diagram of orders of exact exceptions

At every node keep only the order Q of exact coin exceptions. For
each refinement keep only its action on Q. Three constructions recover
the global exact exceptions, all null pieces and all regions.
-/

open SigmaValuation SigmaCompleteLattice LocaleLean.Integration
noncomputable section
namespace CantorSpace
open NullPieces NoAlarm
variable {Y : Type*} [SigmaFrame Y] {ν : SigmaValuation Y}
local notation "X" => RandomOpens
namespace CoinCopy
variable {c d : CoinCopy ν} {ι : Type*}
open Order SigmaSublocale
local notation "W" => ExactCompletion Exact
local notation "μ" => randomValuation

def Covers.system (h : Covers ν) :
    SigmaFrame.DirectedUnion (fun _ : CoinCopy ν => X) Y where
  inc c := c.j
  inj c := c.injective
  step := fun {_ _} k => transition k
  comm := fun {_ _} k => transition_apply k
  one := h.one
  upper := h.upper

theorem Covers.system_price (h : Covers ν) (c : CoinCopy ν) (x : X) :
    ν (h.system.inc c x) = (μ) x := c.price x

/-- The only data retained about a transition. -/
def arrow (c d : CoinCopy ν) (l : c ≤ d) : Exact → Exact :=
  pullExact (transition l) (transition_price l)

theorem arrow_extend (l : c ≤ d) (A : SigmaSublocale X) :
    ExactCompletion.extend (arrow c d l) (fromExact A) =
      fromExact (pullback (transition l) A) :=
  (fromExact_extend (coframe_pullback (transition l)) (f := arrow c d l) (fun _ => rfl) A).symm

theorem arrow_test (l : c ≤ d) : TestAction (arrow c d l) :=
  (exact_action_iff _).mpr ⟨_,⟨coframe_pullback (transition l),fun _ => rfl⟩,fun _ k =>
    k.1.ext_exact random_fitted cheapCovers random_basis (coframe_pullback (transition l)) k.2⟩

variable (h : Covers ν)

abbrev Eventual (ν : SigmaValuation Y) :=
  StageOrder (P := fun _ : CoinCopy ν => Exact) arrow

abbrev Compatible (ν : SigmaValuation Y) :=
  CompatibleSections (P := fun _ : CoinCopy ν => W)
    (fun c d l => ExactCompletion.extend (arrow c d l))

def Covers.exact : ↥ν.exactPieces ≃o Eventual ν :=
  h.system.exactOrder (f := fun _ => μ) h.system_price

def Covers.null : ↥ν.nullPieces ≃o SigmaFilter (Eventual ν) := by
  let := h.regular
  exact h.system.nullOrder (f := fun _ => μ) h.system_price IsRegularσFrame.fitted

def Covers.regions : SigmaSublocale Y ≃o Compatible ν :=
  h.system.model (P := fun _ => W) (fun _ => fromExact) _
    (fun _ _ l => arrow_extend l)

theorem Covers.regions_apply (A : SigmaSublocale Y) (c : CoinCopy ν) :
    (h.regions A).val c = fromExact (directImage c.j A) := rfl

theorem Covers.exact_apply (c : CoinCopy ν) (p : Exact) :
    h.exact (pullExact c.j c.price p) =
      StageOrder.atStage (P := fun _ : CoinCopy ν => Exact) arrow c p :=
  h.system.exactOrder_apply (f := fun _ => μ) h.system_price (i := c) p

end CoinCopy
end CantorSpace
end
