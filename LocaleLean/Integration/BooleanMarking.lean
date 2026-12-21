/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.BooleanNullOrder
import LocaleLean.Integration.NullSymmetry

/-! # Marking the Boolean pieces inside a reconstructed lattice

The order recovers the abstract logic. If the pieces are marked
inside the lattice their placement also recovers the original image
of every observable.
-/

open Order SigmaSublocale SigmaValuation
noncomputable section

namespace Order
variable {P Q L M : Type*} [PartialOrder P] [PartialOrder Q]
  [CompleteLattice L] [CompleteLattice M]

def closedFrom (i : P → L) (a : P) := sSup (i '' closureProfile a)

def openFrom (i : P → L) : Set L := {z | ∃ a : P, IsCompl z (closedFrom i a)}

theorem map_closedFrom (i : P → L) (j : Q → M) (e : P ≃o Q) (k : L ≃o M)
    (r : ∀ x, k (i x) = j (e x)) (a : P) : k (closedFrom i a) = closedFrom j (e a) := by
  rw [closedFrom,k.map_sSup,← sSup_image,closedFrom]
  congr 1
  ext y
  constructor
  · rintro ⟨_,⟨x,h,rfl⟩,rfl⟩
    exact ⟨e x,ClosureBelow.map e h,(r _).symm⟩
  rintro ⟨z,h,rfl⟩
  obtain ⟨x,rfl⟩ := e.surjective z
  exact ⟨_,⟨x,(ClosureBelow.map_iff e _ _).mp h,rfl⟩,r x⟩

end Order

namespace SigmaSublocale.BooleanOrder
variable {X Y : Type*} [SigmaFrame X] [SigmaFrame Y]
  (p : SigmaFrame.HasPrincipalIdeals X) (q : SigmaFrame.HasPrincipalIdeals Y)
  (f : IsFitted X) (g : IsFitted Y)

local notation "B" => BooleanOrder X

include f in
theorem closedFrom_piece (u : X) :
    closedFrom Subtype.val (piece p u) = closedSub u := by
  apply le_antisymm
  · apply _root_.sSup_le
    rintro _ ⟨a,h,rfl⟩
    exact (hull p f a u).mp h
  apply le_of_clear_le p
  intro w l
  exact _root_.le_sSup ⟨piece p w,(hull p f _ u).mpr l,rfl⟩

include p q f g in
theorem respects_iff (k : SigmaSublocale X ≃o SigmaSublocale Y) :
    (∀ z, IsBoolean z ↔ IsBoolean (k z)) ↔ ∃ e : X ≃o Y, k = e.sublocales := by
  constructor
  · intro h
    let t : B ≃o BooleanOrder Y :=
      { toFun := fun a => ⟨_,(h _).mp a.property⟩
        invFun := fun a => ⟨k.symm a.val,(h _).mpr (by rw [k.apply_symm_apply]; exact a.property)⟩
        left_inv := fun a => Subtype.ext (k.symm_apply_apply a.val)
        right_inv := fun a => Subtype.ext (k.apply_symm_apply a.val)
        map_rel_iff' := k.le_iff_le }
    exact ⟨_,extend_unique p q f g t k fun _ => rfl⟩
  rintro ⟨e,rfl⟩ z
  obtain ⟨t,rfl⟩ := (isoEquiv p q f g).surjective e
  constructor
  · intro l
    rw [show (isoEquiv p q f g t).sublocales z = (t ⟨z,l⟩).val from
      isoEquiv_apply _ _ _ _ t ⟨z,l⟩]
    exact (t _).property
  intro l
  obtain ⟨a,h⟩ := t.surjective ⟨_,l⟩
  have eq : a.val = z := (isoEquiv p q f g t).sublocales.injective
    ((isoEquiv_apply _ _ _ _ t _).trans (congrArg Subtype.val h))
  exact eq ▸ a.property

end SigmaSublocale.BooleanOrder

namespace CantorSpace.NullPieces
open NoAlarm
local notation "X" => RandomOpens
local notation "L" => SigmaSublocale RandomOpens
local notation "μ" => randomValuation

open SigmaSublocale.BooleanOrder
local notation "B" => BoundedJoinIdeal Piece

def booleanMark : BooleanPiece → B :=
  fun a => BoundedJoinIdeal.principal ⟨a.val,boolean_zero a⟩

theorem booleanMark_value (a : BooleanPiece) : booleanMark a = reconstruction a.val := rfl

theorem closedFrom_booleanMark (u : X) :
    closedFrom booleanMark (piece random_basis.principalIdeals u) =
      reconstruction (closedSub u) := by
  rw [← closedFrom_piece random_basis.principalIdeals random_fitted]
  exact (map_closedFrom Subtype.val booleanMark (OrderIso.refl _) reconstruction
    (fun _ => rfl) _).symm

theorem marked_opens : openFrom booleanMark = Set.range observed := by
  ext z
  constructor
  · rintro ⟨a,h⟩
    obtain ⟨u,rfl⟩ := piece_onto random_basis.principalIdeals a
    rw [closedFrom_booleanMark] at h
    have k := (IsCoframeMap.of_iso reconstruction.symm).isCompl h
    rw [reconstruction.symm_apply_apply] at k
    exact ⟨u,reconstruction.eq_symm_apply.mp
      ((openSub_isCompl_closedSub u).left_unique k)⟩
  rintro ⟨u,rfl⟩
  refine ⟨piece random_basis.principalIdeals u,?_⟩
  rw [closedFrom_booleanMark]
  exact (IsCoframeMap.of_iso reconstruction).isCompl (openSub_isCompl_closedSub u)

theorem marked_iff (e : Piece ≃o Piece) :
    (∀ a, a ∈ (μ).booleanPieces ↔ e a ∈ (μ).booleanPieces) ↔
      ∃ i : X ≃o X, extend e = i.sublocales := by
  rw [← respects_iff random_basis.principalIdeals random_basis.principalIdeals
    random_fitted random_fitted]
  constructor
  · intro h z
    constructor
    · intro k
      let a : Piece := ⟨z,boolean_zero ⟨z,k⟩⟩
      rw [show extend e z = (e a).val from extend_piece e a]
      exact (h a).mp k
    intro k
    let b : Piece := ⟨extend e z,boolean_zero ⟨_,k⟩⟩
    have l : IsBoolean (e.symm b).val := (h _).mpr
      (by rw [e.apply_symm_apply]; exact k)
    have a : (e.symm b).val = z :=
      (extend e).injective ((extend_piece _ _).trans (congrArg Subtype.val (e.apply_symm_apply b)))
    exact a ▸ l
  intro h a
  have t := h a.val
  rw [extend_piece] at t
  exact t

end CantorSpace.NullPieces
end
