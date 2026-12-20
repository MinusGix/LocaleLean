/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.SigmaSublocale.CompatibilityLogic
import LocaleLean.Integration.ObservableClassification
import LocaleLean.Integration.CoinCoverElements

/-! # The Boolean exceptions

On a fitted logic with a faithful finite law whose nulls cover,
every Boolean sublocale is null. Give just these exceptions and
the relation that a pair has a common Boolean upper bound. This
recovers the observable logic, including its isomorphisms.
-/

open Order SigmaSublocale SigmaSublocale.BooleanOrder
noncomputable section
namespace SigmaValuation
variable {X Y : Type*} [SigmaFrame X] [SigmaFrame Y]
  {μ : SigmaValuation X} {ν : SigmaValuation Y}
  (i : IsFitted X) (f : Random.IsFaithful μ)
  (c : SupSet.sSup μ.nullPieces = ⊤)
local notation "S" => BooleanOrder X

include f in
theorem boolean_countable (a : S) : HasCountableSubcover a.val := by
  obtain ⟨u,rfl⟩ := piece_onto f.principalIdeals a
  exact f.clear_countable u

include f c in
theorem boolean_null (a : S) : μ.outerSub a.val = 0 :=
  (boolean_countable f a).mem μ.nullPieces_lower μ.nullPieces_closed c

variable [μ.IsFiniteValuation] [ν.IsFiniteValuation]

include i f c in
theorem no_closed_boolean : ∀ v : X, IsBoolean (closedSub v) → v = ⊤ :=
  (Random.null_join_eq_top_iff μ i f).mp c

def logicFromBoolean :
    X ≃o RelationOpens (BooleanOrder.compatible (X := X)) :=
  fromRelation f.principalIdeals i (no_closed_boolean i f c)

variable (j : IsFitted Y) (g : Random.IsFaithful ν)
  (d : SupSet.sSup ν.nullPieces = ⊤)
local notation "G" => (BooleanOrder.compatible (X := X))
local notation "H" => (BooleanOrder.compatible (X := Y))

def isosFromBoolean : (G ≃r H) ≃ (X ≃o Y) :=
  relationIsoEquiv f.principalIdeals i (no_closed_boolean i f c)
    g.principalIdeals j (no_closed_boolean j g d)

theorem isosFromBoolean_apply (e : G ≃r H) (a : S) :
    (isosFromBoolean i f c j g d e).sublocales a.val = (e a).val :=
  relationIso_apply f.principalIdeals i (no_closed_boolean i f c)
    g.principalIdeals j (no_closed_boolean j g d) e a

end SigmaValuation

open SigmaValuation

namespace CantorSpace.NullPieces
open NoAlarm
local notation "X" => RandomOpens
local notation "L" => SigmaSublocale RandomOpens
local notation "μ" => randomValuation

abbrev BooleanPiece := BooleanOrder X

theorem boolean_zero (a : BooleanPiece) : (μ).outerSub a.val = 0 :=
  boolean_null randomValuation_faithful all_null_join_top a

theorem boolean_no_exact (a : BooleanPiece) {Z : L} (l : Z ≤ a.val) (h : IsGDelta Z) :
    Z = ⊥ :=
  exact_below_cover ⟨_,boolean_countable randomValuation_faithful a⟩ h l

theorem boolean_no_probability (a : BooleanPiece) :
    ¬ ∃ ν : SigmaValuation a.val.Quotient, ν.IsProbabilityValuation :=
  (Random.null_iff_no_probability _ random_fitted _ randomValuation_faithful).mp (boolean_zero a)

/-- The compatibility structure is unpriced. -/
def fromBoolean : X ≃o RelationOpens (BooleanOrder.compatible («X» := X)) :=
  logicFromBoolean random_fitted randomValuation_faithful all_null_join_top

local notation "R" => (BooleanOrder.compatible («X» := RandomOpens))

def booleanSymmetries : (R ≃r R) ≃ (X ≃o X) :=
  isosFromBoolean random_fitted randomValuation_faithful all_null_join_top
    random_fitted randomValuation_faithful all_null_join_top

theorem booleanSymmetries_apply (e : R ≃r R) (a : BooleanPiece) :
    (booleanSymmetries e).sublocales a.val = (e a).val :=
  isosFromBoolean_apply random_fitted randomValuation_faithful all_null_join_top
    random_fitted randomValuation_faithful all_null_join_top e a

theorem booleanSymmetries_orbit (ν : SigmaValuation X) [IsProbabilityValuation ν]
    (h : Random.IsFaithful ν) :
    ∃ e : R ≃r R, ∀ u, μ u = ν (booleanSymmetries e u) := by
  obtain ⟨f,t⟩ := faithful_law_orbit ν h
  exact ⟨booleanSymmetries.symm f,by rw [booleanSymmetries.apply_symm_apply]; exact t⟩

end CantorSpace.NullPieces
end
