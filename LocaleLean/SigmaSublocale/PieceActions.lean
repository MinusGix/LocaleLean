/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.SigmaSublocale.CoframeMaps
import LocaleLean.SigmaSublocale.IdealLattice

/-! # Extending inverse images from a lower family of pieces

For a map on pieces, test finite joins, nonempty meets, a local cover
and a compatibility condition for cutting a generated ideal by an
image piece. Only the two orders and their completions enter the tests.
-/

namespace Order
variable {P L K : Type*} [CompleteLattice L] [CompleteLattice K]
  (j : P → L) (f : P → K)

/-- The least monotone candidate, formed by joining the prescribed values. -/
noncomputable def pieceExtension (x : L) : K := ⨆ p, ⨆ _ : j p ≤ x, f p

/-- Every comparison can be checked on the indicated pieces. -/
def LocallyCovers (f : P → K) : Prop :=
  ∀ z w, (∀ p, z ⊓ f p ≤ w) → z ≤ w

/-- A coframe action specified on pieces. In the application j and f
take values in ideal completions and j is the principal ideal map. -/
structure PieceAction : Prop where
  bot : ∀ p, j p = ⊥ → f p = ⊥
  sup : ∀ p q r, j r = j p ⊔ j q → f r = f p ⊔ f q
  meet : ∀ (S : Set P), S.Nonempty → ∀ r, j r = sInf (j '' S) → f r = sInf (f '' S)
  cover : LocallyCovers f
  cut : ∀ x p r, j r = x ⊓ j p → pieceExtension j f x ⊓ f p ≤ f r

/-- Cutting any element by a piece stays among the pieces. -/
def HasCuts (j : P → L) : Prop := ∀ x p, ∃ r, j r = x ⊓ j p

theorem BoundedJoinIdeal.hasCuts {Q : Type*} [PartialOrder Q]
    (lubs : ∀ S : Set Q, ∀ p : Q, p ∈ upperBounds S → ∃ q, IsLUB S q) :
    HasCuts (BoundedJoinIdeal.principal : Q → BoundedJoinIdeal Q) := by
  intro I p
  let S := (I ⊓ principal p).val
  obtain ⟨q,h⟩ := lubs S p fun x hx => (mem_inf.mp hx).2
  exact ⟨q,le_antisymm (principal_le_iff.mpr ((I ⊓ principal p).property.2 S
    (Set.Subset.refl _) q h)) h.1⟩

variable {j f}

namespace PieceAction
variable (a : PieceAction j f)
include a

theorem mono {p q} (le : j p ≤ j q) : f p ≤ f q :=
  sup_eq_right.mp (a.sup p q q (sup_eq_right.mpr le).symm).symm

theorem on_piece (p : P) : pieceExtension j f (j p) = f p :=
  le_antisymm (iSup_le fun _ => iSup_le fun h => a.mono h)
    (le_iSup_of_le p (le_iSup_of_le le_rfl le_rfl))

omit a in
theorem extension_mono (j : P → L) (f : P → K) : Monotone (pieceExtension j f) :=
  fun _ _ le => iSup_le fun p => iSup_le fun hp =>
    le_iSup_of_le p (le_iSup_of_le (hp.trans le) le_rfl)

theorem coframe (cuts : HasCuts j)
    (dist : ∀ x y p, (x ⊔ y) ⊓ j p = x ⊓ j p ⊔ y ⊓ j p) :
    IsCoframeMap (pieceExtension j f) where
  map_bot := bot_unique (iSup_le fun p => iSup_le fun le => (a.bot p (bot_unique le)).le)
  map_sup x y := by
    have m := extension_mono j f
    refine le_antisymm (a.cover _ _ fun p => ?_)
      (sup_le (m le_sup_left) (m le_sup_right))
    obtain ⟨r,hr⟩ := cuts (x ⊔ y) p
    obtain ⟨u,hu⟩ := cuts x p
    obtain ⟨v,hv⟩ := cuts y p
    refine (a.cut _ _ _ hr).trans ?_
    rw [a.sup u v r (by rw [hr,hu,hv,dist])]
    exact sup_le_sup (le_iSup_of_le u (le_iSup_of_le (hu.le.trans inf_le_left) le_rfl))
      (le_iSup_of_le v (le_iSup_of_le (hv.le.trans inf_le_left) le_rfl))
  map_sInf S := by
    refine le_antisymm (le_sInf (by
      rintro _ ⟨x,hx,rfl⟩
      exact extension_mono j f (sInf_le hx))) (a.cover _ _ fun p => ?_)
    obtain ⟨r,hr⟩ := cuts (sInf S) p
    let T := {q | ∃ x ∈ insert ⊤ S, j q = x ⊓ j p}
    have ne : T.Nonempty := ⟨p,⊤,Set.mem_insert _ _,(top_inf_eq _).symm⟩
    have eq : j r = sInf (j '' T) := by
      rw [hr]
      apply le_antisymm
      · apply le_sInf
        rintro _ ⟨q,⟨x,hx,he⟩,rfl⟩
        rw [he]
        exact inf_le_inf_right _ (hx.elim (fun t => t.symm ▸ le_top) sInf_le)
      refine le_inf (le_sInf ?_) (sInf_le (Set.mem_image_of_mem _
        (show p ∈ T from ⟨⊤,Set.mem_insert _ _,(top_inf_eq _).symm⟩)))
      intro x hx
      obtain ⟨q,hq⟩ := cuts x p
      exact (sInf_le (Set.mem_image_of_mem _ (show q ∈ T from
        ⟨x,Set.mem_insert_of_mem _ hx,hq⟩))).trans (hq.le.trans inf_le_left)
    apply le_trans _ (show f r ≤ pieceExtension j f (sInf S) from
      le_iSup_of_le r (le_iSup_of_le (hr.le.trans inf_le_left) le_rfl))
    rw [a.meet T ne r eq]
    apply le_sInf
    rintro _ ⟨q,⟨x,hx,hq⟩,rfl⟩
    rcases hx with eq | mem
    · rw [eq,top_inf_eq] at hq
      exact inf_le_right.trans (a.mono hq.ge)
    exact (inf_le_inf_right _ (sInf_le (Set.mem_image_of_mem _ mem))).trans (a.cut x p q hq)

end PieceAction

variable {F : L → K} (h : IsCoframeMap F) (agree : ∀ p, F (j p) = f p)
include h agree

theorem IsCoframeMap.pieceAction (cover : LocallyCovers f) : PieceAction j f where
  bot p eq := by rw [← agree,eq,h.map_bot]
  sup p q r eq := by rw [← agree,eq,h.map_sup,agree,agree]
  meet S _ r eq := by rw [← agree,eq,h.map_sInf,Set.image_image,funext agree]
  cover := cover
  cut x p r eq := by
    rw [← agree r,eq,h.map_inf,agree]
    exact inf_le_inf_right _ (iSup_le fun q => iSup_le fun le =>
      (agree q).ge.trans (h.mono le))

theorem IsCoframeMap.eq_extension (cover : LocallyCovers f) (cuts : HasCuts j) :
    F = pieceExtension j f := by
  funext x
  refine le_antisymm (cover _ _ fun p => ?_) (iSup_le fun p => iSup_le fun le =>
    (agree p).ge.trans (h.mono le))
  obtain ⟨r,eq⟩ := cuts x p
  rw [← agree p,← h.map_inf,← eq,agree]
  exact le_iSup_of_le r (le_iSup_of_le (eq.le.trans inf_le_left) le_rfl)

end Order
