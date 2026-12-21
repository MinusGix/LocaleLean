/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.NullMaps
import LocaleLean.SigmaSublocale.PieceActions
import LocaleLean.Integration.NullObservables

/-! # Intrinsic test for maps of the random null order

All coframe endomorphisms restrict. A function on the pieces comes
from a unique coframe map iff it passes the five order tests. With
an observable family selected, one extra condition recognizes maps
coming from the underlying σ-locale.
-/

namespace CantorSpace.NullPieces
open Order Order.BoundedJoinIdeal NoAlarm SigmaSublocale
noncomputable section
local notation "X" => RandomOpens
local notation "L" => SigmaSublocale X
local notation "J" => BoundedJoinIdeal Piece
local notation "μ" => randomValuation

/-- The test and its candidate extension use only the abstract piece order. -/
def ActionTest (f : Piece → Piece) : Prop := PieceAction principal (principal ∘ f)

def action (f : Piece → Piece) : J → J := pieceExtension principal (principal ∘ f)

def onRegions (f : Piece → Piece) : L → L := reconstruction.symm ∘ action f ∘ reconstruction

theorem reconstruction_principal (p : Piece) : reconstruction p.val = principal p := rfl

private theorem distributive (I K : J) (p : Piece) :
    (I ⊔ K) ⊓ principal p = I ⊓ principal p ⊔ K ⊓ principal p := by
  apply reconstruction.symm.injective
  simp only [OrderIso.map_inf,OrderIso.map_sup,inf_sup_right]

namespace ActionTest
variable {f : Piece → Piece} (t : ActionTest f)
include t

theorem coframe : IsCoframeMap (action f) :=
  PieceAction.coframe t (hasCuts piece_lubs) distributive

theorem apply (p : Piece) : action f (principal p) = principal (f p) :=
  PieceAction.on_piece t p

theorem regions : IsCoframeMap (onRegions f) :=
  ((IsCoframeMap.of_iso reconstruction).comp t.coframe).comp
    (IsCoframeMap.of_iso reconstruction.symm)

theorem piece (p : Piece) : onRegions f p.val = (f p).val := by
  unfold onRegions
  simp only [Function.comp_apply,reconstruction_principal,t.apply]
  exact reconstruction.symm_apply_apply _

end ActionTest

/-- Every coframe map automatically takes fair nulls to fair nulls. -/
def onPieces {F : L → L} (h : IsCoframeMap F) (p : Piece) : Piece :=
  ⟨F p.val,h.null μ random_fitted random_fitted randomValuation_faithful p.property⟩

variable {F : L → L} (h : IsCoframeMap F) {f : Piece → Piece}
  (agree : ∀ p : Piece, F p.val = (f p).val)
include h agree in
theorem action_test : ActionTest f := by
  have cm := ((IsCoframeMap.of_iso reconstruction.symm).comp h).comp
    (IsCoframeMap.of_iso reconstruction)
  have values (p : Piece) :
      (reconstruction ∘ F ∘ reconstruction.symm) (principal p) = principal (f p) := by
    rw [← reconstruction_principal,Function.comp_apply,Function.comp_apply,
      reconstruction.symm_apply_apply,agree,reconstruction_principal]
  refine cm.pieceAction values ?_
  intro A B le
  obtain ⟨Z,rfl⟩ := reconstruction.surjective A
  apply reconstruction.le_symm_apply.mp
  conv_lhs => rw [h.local_cover random_fitted cheapCovers random_basis Z]
  apply _root_.iSup_le
  intro p
  apply reconstruction.le_symm_apply.mpr
  rw [reconstruction.map_inf,agree,reconstruction_principal]
  exact le p

include h agree in
theorem action_unique : F = onRegions f :=
  h.ext_exact random_fitted cheapCovers random_basis (action_test h agree).regions
    (fun q => (agree q.val).trans ((action_test h agree).piece _).symm)

theorem action_iff (f : Piece → Piece) :
    ActionTest f ↔ ∃! F : L → L, IsCoframeMap F ∧ ∀ p : Piece, F p.val = (f p).val := by
  constructor
  · intro t
    exact ⟨_,⟨t.regions,t.piece⟩,fun _ k => action_unique k.1 k.2⟩
  rintro ⟨_,⟨k,eq⟩,_⟩
  exact action_test k eq

/-- A single extra test uses a chosen observable family. -/
theorem logic_action_iff (f : Piece → Piece) :
    (∃! a : X →σ X, ∀ p : Piece, pullback a p.val = (f p).val) ↔
    ActionTest f ∧ ∀ u, action f (observed u) ∈ Set.range observed := by
  have eq : (∀ u, action f (observed u) ∈ Set.range observed) ↔
      ∀ u, onRegions f (openSub u) ∈ Set.range openSub := by
    constructor
    · intro w u
      obtain ⟨v,hv⟩ := w u
      exact ⟨v,(reconstruction.symm_apply_apply _).symm.trans (congrArg reconstruction.symm hv)⟩
    intro w u
    obtain ⟨v,hv⟩ := w u
    exact ⟨v,(congrArg reconstruction hv).trans (reconstruction.apply_symm_apply _)⟩
  rw [eq]
  constructor
  · rintro ⟨a,t,_⟩
    refine ⟨action_test (coframe_pullback a) t,?_⟩
    rw [← action_unique (coframe_pullback a) t]
    exact fun u => ⟨_,(pullback_openSub a u).symm⟩
  rintro ⟨t,op⟩
  obtain ⟨a,u,uniq⟩ := (pullback_iff_opens t.regions).mpr op
  exact ⟨a,fun p => (congrFun u _).trans (t.piece p),fun b k =>
    uniq b (action_unique (coframe_pullback b) k)⟩

/-- Equivalence on endomorphisms, with no invertibility restriction. -/
def coframeActions : {F : L → L // IsCoframeMap F} ≃ {f : Piece → Piece // ActionTest f} where
  toFun F := ⟨onPieces F.property,action_test F.property fun _ => rfl⟩
  invFun f := ⟨_,f.property.regions⟩
  left_inv F := Subtype.ext (action_unique F.property (f := onPieces F.property) fun _ => rfl).symm
  right_inv f := Subtype.ext (funext fun p => Subtype.ext (f.property.piece p))

end
end CantorSpace.NullPieces
