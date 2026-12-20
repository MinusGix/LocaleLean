/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.NullBoolean
import LocaleLean.SigmaSublocale.IdealTests

/-! # All possible images of the random observables

Candidate open families can be certified entirely within the abstract piece
order. Every passing family is obtained from the original by a null-order
symmetry, unique for a labeled family.
-/

open Order Observable
open SigmaSublocale (openSub IsFitted)

namespace Random
variable {X Y : Type*} [SigmaFrame X] [SigmaFrame Y]
  (μ : SigmaValuation X) (ν : SigmaValuation Y)
  [SigmaValuation.IsFiniteValuation μ] [SigmaValuation.IsFiniteValuation ν]
  (fit : IsFitted X) (fy : IsFitted Y) (f : SigmaSublocale X ≃o SigmaSublocale Y)
  (mark : f (ran μ) = ran ν)

include fit fy mark in
theorem iso_null_iff (A : SigmaSublocale X) :
    ν.outerSub (f A) = 0 ↔ μ.outerSub A = 0 := by
  rw [null_iff_rareAt ν fy, null_iff_rareAt μ fit, ← mark, RareAt.map_iff]

/-- Restriction to null pieces. For two faithful laws the marking
hypothesis is automatic. -/
noncomputable def nullOrderIso : ↥μ.nullPieces ≃o ↥ν.nullPieces where
  toFun N := ⟨_, (iso_null_iff μ ν fit fy f mark _).mpr N.property⟩
  invFun M := ⟨f.symm M.val, (iso_null_iff μ ν fit fy f mark _).mp
    (by rw [f.apply_symm_apply]; exact M.property)⟩
  left_inv _ := Subtype.ext (f.symm_apply_apply _)
  right_inv _ := Subtype.ext (f.apply_symm_apply _)
  map_rel_iff' := f.le_iff_le

end Random

namespace CantorSpace.NullPieces
open NoAlarm
noncomputable section
local notation "X" => RandomOpens
local notation "L" => SigmaSublocale X
local notation "B" => BoundedJoinIdeal Piece

/-- The original family, marked inside the completion of P. -/
def observed (u : X) : B := reconstruction (openSub u)

theorem piece_lubs (S : Set Piece) (p : Piece) (upper : p ∈ upperBounds S) :
    ∃ q, IsLUB S q := by
  obtain ⟨q, h, _⟩ := BoundedJoinIdeal.lub_of_bound randomValuation.nullPieces_lower S
    p.property (fun _ hx => upper hx)
  exact ⟨q, h⟩

/-- Rarity in the reconstructed order is exactly principality. -/
theorem rare_iff_principal (I : B) :
    Order.IsRare I ↔ ∃ p : Piece, I = BoundedJoinIdeal.principal p := by
  obtain ⟨Y, rfl⟩ := reconstruction.surjective I
  rw [IsRare.map_iff, ← Random.null_iff_rare _ random_fitted randomValuation_faithful]
  constructor
  · exact fun h => ⟨⟨Y, h⟩, rfl⟩
  rintro ⟨p, e⟩
  have eq : Y = p.val := reconstruction.injective e
  exact eq.symm ▸ p.property

/-- Every ambient order symmetry restricts, with no numerical constraint. -/
def restrict (f : L ≃o L) : Piece ≃o Piece :=
  Random.nullOrderIso _ _ random_fitted random_fitted f (by
    rw [(Random.ran_eq_top_iff _ random_fitted).mpr randomValuation_faithful, f.map_top])

@[simp] theorem restrict_val (f : L ≃o L) (p : Piece) :
    (restrict f p).val = f p.val := rfl

@[simp] theorem extend_restrict (f : L ≃o L) : extend (restrict f) = f :=
  (extend_unique _ _ (fun p => (restrict_val _ p).symm)).symm

@[simp] theorem restrict_extend (e : Piece ≃o Piece) : restrict (extend e) = e := by
  apply OrderIso.ext
  funext p
  exact Subtype.ext (extend_piece e p)

/-- Restricting and extending are inverse bijections. -/
def symmetryEquiv : (Piece ≃o Piece) ≃ (L ≃o L) :=
  ⟨extend, restrict, restrict_extend, extend_restrict⟩

theorem extend_observed (e : Piece ≃o Piece) (u : X) :
    reconstruction (extend e (openSub u)) = BoundedJoinIdeal.congr e (observed u) :=
  reconstruction.apply_symm_apply _

/-- Exact classification of labeled families using only the candidate
σ-frame and comparisons and ideal membership in the null order. -/
theorem observable_iff (t : X → B) :
    PieceTests t ↔ ∃! e : Piece ≃o Piece, ∀ u, BoundedJoinIdeal.congr e (observed u) = t u := by
  constructor
  · intro h
    obtain ⟨g, hg, unique⟩ := (presentation_iff random_fitted).mp
      (h.presentation piece_lubs random_basis.principalIdeals)
    let f := g.trans reconstruction.symm
    refine ⟨restrict f, fun u => ?_, fun e he => ?_⟩
    · rw [← extend_observed, extend_restrict]
      exact (reconstruction.apply_symm_apply _).trans (hg u)
    have eq := unique ((extend e).trans reconstruction) fun u =>
      (extend_observed e u).trans (he u)
    have ef : extend e = f := by
      apply OrderIso.ext
      funext Y
      exact reconstruction.injective
        ((DFunLike.congr_fun eq Y).trans (reconstruction.apply_symm_apply _).symm)
    rw [← ef, restrict_extend]
  rintro ⟨e, he, _⟩
  have eq : t = ((extend e).trans reconstruction) ∘ openSub :=
    funext fun u => (he u).symm.trans (extend_observed e u).symm
  rw [eq]
  exact (of_iso random_fitted _).pieceTests

/-- Unlabeled version. The choice of labels accounts for possible
automorphisms of the σ-frame of observables. -/
theorem observable_range_iff (S : Set B) :
    (∃ t : X → B, PieceTests t ∧ Set.range t = S) ↔
      ∃ e : Piece ≃o Piece, BoundedJoinIdeal.congr e '' Set.range observed = S := by
  constructor
  · rintro ⟨t, ht, rfl⟩
    obtain ⟨e, he, _⟩ := (observable_iff t).mp ht
    exact ⟨e, by rw [← Set.range_comp, show BoundedJoinIdeal.congr e ∘ observed = t from funext he]⟩
  rintro ⟨e, rfl⟩
  exact ⟨((extend e).trans reconstruction) ∘ openSub, (of_iso random_fitted _).pieceTests,
    by rw [← Set.range_comp]; exact congrArg Set.range (funext (extend_observed e))⟩

end
end CantorSpace.NullPieces
