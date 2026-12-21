/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.CarrierThinning
import LocaleLean.Integration.AvoidMeets

/-! # Rare pairwise overlaps contain whole boundaries

Cut both carriers down to a closed region inside their join,
preserving a nonempty intersection. There the intersection
of two mutually singular carriers is a whole event boundary.
-/

open Order
namespace Order
variable {L : Type*} [Coframe L] {A B C Y T : L} {ι κ : Type*}

theorem regular_sup (r : ￢￢A = A) (s : ￢￢B = B) : ￢￢(A ⊔ B) = A ⊔ B :=
  le_antisymm hnot_hnot_le (sup_le (r.ge.trans (hnot_le_hnot (hnot_le_hnot le_sup_left)))
    (s.ge.trans (hnot_le_hnot (hnot_le_hnot le_sup_right))))

theorem le_hnot_of_rare_inf (s : ￢￢B = B) (t : IsRare (A ⊓ B)) : B ≤ ￢A := by
  apply s.ge.trans
  rw [hnot_le_iff_codisjoint_left,codisjoint_iff,← hnot_inf]
  exact rare_iff_hnot.mp t

theorem boundary_on_cut (r : ￢￢A = A) (s : ￢￢B = B)
    (t : IsRare (A ⊓ B)) (c : IsComplemented C) (l : C ≤ A ⊔ B) :
    A ⊓ B ⊓ C = ￢(A ⊓ C) ⊓ ￢￢(A ⊓ C) := by
  rw [regular_cut r c,hnot_inf]
  obtain ⟨E,h⟩ := c
  rw [h.hnot_eq]
  have a : ￢A ≤ B ⊔ E := by
    rw [hnot_le_iff_codisjoint_right,codisjoint_iff,← sup_assoc]
    exact top_unique (h.sup_eq_top.ge.trans (sup_le_sup l le_rfl))
  exact le_antisymm (le_inf
    (inf_le_left.trans (inf_le_right.trans (le_sup_of_le_left (le_hnot_of_rare_inf s t))))
    (inf_le_inf inf_le_left le_rfl))
    (le_inf (le_inf (inf_le_right.trans inf_le_left) (h.inf_left_le_of_le_sup_right
      (a := (￢A ⊔ E) ⊓ (A ⊓ C))
      (inf_le_left.trans (sup_le a le_sup_right)) |>.trans' (le_inf le_rfl
        (inf_le_right.trans inf_le_right)))) (inf_le_right.trans inf_le_right))

end Order

open scoped ENNReal
open SigmaCompleteLattice
noncomputable section
namespace SigmaValuation.FiniteLaw
variable {X : Type*} [SigmaFrame X]
  {μ ν ρ τ : FiniteLaw X} {A B : SigmaSublocale X}
open LocaleLean.Integration Order SigmaSublocale RegularAvoidance
variable {ι : Type*} [Nonempty ι] [Countable ι]
  (g : ClopenGenerated X) (b : SigmaFrame.HasCountableBasis X)
local notation "L" => SigmaSublocale X

variable (f : Random.IsFaithful μ.val)
include f g b

theorem pair_cut (r : ￢￢A = A) (s : ￢￢B = B) (n : A ⊓ B ≠ ⊥) :
    ∃ u, closedSub u ≤ A ⊔ B ∧ A ⊓ B ⊓ closedSub u ≠ ⊥ := by
  let R : Bool → L := fun | false => A | true => B
  have e : (⨅ i, R i) = A ⊓ B := le_antisymm
    (le_inf (_root_.iInf_le R false) (_root_.iInf_le R true))
    (_root_.le_iInf fun | false => inf_le_left | true => inf_le_right)
  have k : ∀ i, ￢￢(R i) = R i := fun | false => r | true => s
  have l : ∀ i, R i ≤ A ⊔ B := fun | false => le_sup_left | true => le_sup_right
  have t := separate_meet g b f (regular_sup r s) R k l (e.symm ▸ n)
  rwa [e] at t

theorem binary_boundary (k : RegularMeet Bool A) (t : IsRare A) (n : A ≠ ⊥) :
    ∃ x : L, ￢x ⊓ ￢￢x ≤ A ∧ ￢x ⊓ ￢￢x ≠ ⊥ := by
  obtain ⟨R,S,r,s,rfl⟩ := regularMeet_pair.mp k
  obtain ⟨u,l,z⟩ := pair_cut g b f r s n
  have e := boundary_on_cut r s t ⟨_,closedSub_isCompl_openSub u⟩ l
  exact ⟨_,e.ge.trans inf_le_left,e ▸ z⟩

theorem withoutPairs_iff : A ∈ withoutMeets Bool L ↔ IsRare A ∧ NoBoundary A := by
  refine ⟨fun h => ⟨rare_of_withoutMeets h,noBoundary_of_withoutMeets h⟩,?_⟩
  rintro ⟨r,q⟩ T l k
  by_contra n
  obtain ⟨x,a,z⟩ := binary_boundary g b f k (fun _ h =>
    r _ (h.trans (sup_le_sup l le_rfl))) n
  exact z (q x (a.trans l))

theorem binary_decomposition (k : RegularMeet Bool A) (t : IsRare A) :
    A = ⨆ x : L, ⨆ _ : ￢x ⊓ ￢￢x ≤ A, ￢x ⊓ ￢￢x := by
  refine le_antisymm ((basis_regions X) _ _ ?_) (_root_.iSup_le fun _ =>
    _root_.iSup_le fun h => h)
  rintro U ⟨V,c⟩ j
  apply c.le_left_iff.mpr
  rw [disjoint_iff]
  by_contra n
  obtain ⟨x,l,z⟩ := binary_boundary g b f (k.cut ⟨_,c.symm⟩)
    (fun _ h => t _ (h.trans (sup_le_sup inf_le_left le_rfl))) n
  apply z
  refine bot_unique (c.disjoint (le_trans ?_ j) (l.trans inf_le_right))
  exact le_iSup₂_of_le x (l.trans inf_le_left) le_rfl

end SigmaValuation.FiniteLaw
end
