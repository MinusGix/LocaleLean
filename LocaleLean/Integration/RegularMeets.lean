/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.RegularCovers
import LocaleLean.Integration.RecoverUpper

/-! # Meets of regular regions and rarity relative to them

The index type records an upper bound on the number of factors.
A nonempty index type allows padding by repetitions. No basis or
size assumption is used for stability under complemented cuts.
-/

open Order
namespace Order
variable {L : Type*} [Coframe L] {A B C Y T : L} {ι κ : Type*}

theorem rareAt_iff_noCut (b : ComplementedBasis L) :
    RareAt Y T ↔ ¬ ContainsCut T Y := by
  constructor
  · rintro h ⟨C,⟨D,c⟩,l,n⟩
    exact n (c.symm.disjoint.mono_left
      (h D (c.le_sup_right_iff_inf_left_le.mpr l))).eq_bot
  intro h V l
  apply b
  rintro U ⟨C,c⟩ k
  refine c.le_left_iff.mpr (disjoint_iff.mpr (Classical.byContradiction fun n =>
    h ⟨C,⟨_,c.symm⟩,?_,n⟩))
  exact c.symm.inf_left_le_of_le_sup_right (l.trans (sup_le_sup le_rfl k))

theorem RareAt.down (h : RareAt Y T) (l : A ≤ T) : RareAt Y A :=
  fun _ k => h _ (k.trans (sup_le_sup l le_rfl))

theorem RareAt.cut (b : ComplementedBasis L) (h : RareAt Y T) (c : IsComplemented C) :
    RareAt (Y ⊓ C) T := by
  rw [rareAt_iff_noCut b] at h ⊢
  rintro ⟨W,w,l,n⟩
  exact h ⟨C ⊓ W,c.inf w,by rwa [← inf_assoc],by rwa [← inf_assoc]⟩

theorem RareAt.rare_of_le (b : ComplementedBasis L) (h : RareAt Y T) (l : T ≤ Y) :
    IsRare T := by
  apply b.rare_iff.mpr
  intro C m c
  by_contra n
  apply (rareAt_iff_noCut b).mp h
  refine ⟨C,c,inf_le_right.trans m,?_⟩
  rwa [inf_eq_right.mpr (m.trans l)]

theorem regular_cut (r : ￢￢A = A) (c : IsComplemented C) :
    ￢￢(A ⊓ C) = A ⊓ C := by
  obtain ⟨B,h⟩ := c
  apply le_antisymm hnot_hnot_le
  apply h.le_sup_right_iff_inf_left_le.mp
  refine r.ge.trans (hnot_le_iff_codisjoint_right.mpr ?_)
  rw [codisjoint_iff,← sup_assoc,sup_right_comm,← h.hnot_eq,← hnot_inf,sup_hnot_self]

def RegularMeet (ι : Type*) (A : L) : Prop :=
  ∃ R : ι → L, (∀ i, ￢￢(R i) = R i) ∧ A = ⨅ i, R i

theorem RegularMeet.expand (h : RegularMeet ι A) {p : κ → ι} (s : Function.Surjective p) :
    RegularMeet κ A := by
  obtain ⟨R,k,rfl⟩ := h
  exact ⟨fun j => R (p j),fun _ => k _,(s.iInf_comp R).symm⟩

theorem RegularMeet.cut [Nonempty ι] (h : RegularMeet ι A) (c : IsComplemented C) :
    RegularMeet ι (A ⊓ C) := by
  obtain ⟨R,k,rfl⟩ := h
  exact ⟨fun i => R i ⊓ C,fun i => regular_cut (k i) c,iInf_inf⟩

theorem regular_meet [Nonempty ι] (r : ￢￢A = A) : RegularMeet ι A :=
  ⟨fun _ => A,fun _ => r,iInf_const.symm⟩

theorem RegularMeet.sequence [Nonempty ι] [Countable ι] (r : RegularMeet ι A) :
    RegularMeet ℕ A :=
  r.expand (exists_surjective_nat ι).choose_spec

theorem regularMeet_pair : RegularMeet Bool Y ↔
    ∃ A B, ￢￢A = A ∧ ￢￢B = B ∧ Y = A ⊓ B := by
  constructor
  · rintro ⟨R,k,rfl⟩
    exact ⟨R false,R true,k _,k _,le_antisymm (le_inf (iInf_le _ _) (iInf_le _ _))
      (le_iInf fun | false => inf_le_left | true => inf_le_right)⟩
  rintro ⟨A,B,a,d,rfl⟩
  let R : Bool → L := fun | false => A | true => B
  refine ⟨R,?_,le_antisymm (le_iInf fun | false => inf_le_left | true => inf_le_right)
    (le_inf (iInf_le R false) (iInf_le R true))⟩
  rintro (_|_)
  · exact a
  exact d

theorem boundary_meet (x : L) : RegularMeet Bool (￢x ⊓ ￢￢x) :=
  regularMeet_pair.mpr ⟨_,_,hnot_hnot_hnot _,hnot_hnot_hnot _,rfl⟩

end Order
