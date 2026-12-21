/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.ComplementedReconstruction

/-! # Complemented separation of disjoint regions

A disjoint pair admits a single complemented decision separating its
members. In particular every complemented element of a lower interval
is the restriction of an ambient complemented element.
-/

open Order LocaleLean.Integration
noncomputable section
namespace Order
variable {L M : Type*} [Coframe L] [Coframe M] {A B : L} {F : L → M}
variable (b : ComplementedBasis L) (k : CountableMeetsAt (⊥ : L))
include b k

theorem ComplementedBasis.separate_disjoint (d : Disjoint A B) :
    ∃ c : Clopen L, A ≤ c.elt ∧ B ≤ c.compl := by
  let I := avoided A ∪ avoided B
  have h : IsLowerSet I := (avoided_lower A).union (avoided_lower B)
  have l {x : L} (s : avoided x ⊆ I) : avoidAll I ≤ x :=
    (le_avoidAll.mpr fun _ m => le_avoidAll.mp le_rfl _ (s m)).trans
      (avoidAll_avoided b x).le
  obtain ⟨f,w,p,t⟩ := avoidAll_refine k h (Or.inl le_top) (a := ⊤)
    (d (l Set.subset_union_left) (l Set.subset_union_right))
  let S := {i | f i ∈ avoided B}
  obtain ⟨u,z⟩ := t.restrict p S
  refine ⟨u,u.isCompl'.le_left_iff.mpr ?_,(z B).mpr fun _ m => m⟩
  apply disjoint_iff.mpr
  apply bot_unique
  change A ⊓ u.compl ≤ (⊤ : Clopen L).compl
  apply (t _).mpr
  intro i
  by_cases m : i ∈ S
  · exact inf_le_right.trans ((z _).mp le_rfl i m)
  exact inf_le_left.trans ((w i).resolve_right m)

theorem ComplementedBasis.restrict_complement {Y U V : L} (d : Disjoint U V)
    (t : U ⊔ V = Y) : ∃ c : Clopen L, Y ⊓ c.elt = U ∧ Y ⊓ c.compl = V := by
  obtain ⟨c,l,r⟩ := b.separate_disjoint k d
  refine ⟨c,?_,?_⟩
  · rw [← t,inf_sup_right,inf_eq_left.mpr l,(c.isCompl'.symm.disjoint.mono_left r).eq_bot,
      sup_bot_eq]
  rw [← t,inf_sup_right,inf_eq_left.mpr r,(c.isCompl'.disjoint.mono_left l).eq_bot,bot_sup_eq]

theorem ComplementedBasis.iic_lift {Y : L} {U : Set.Iic Y} (d : IsComplemented U) :
    ∃ c : Clopen L, Y ⊓ c.elt = U.val := by
  obtain ⟨V,k'⟩ := d
  obtain ⟨c,t,_⟩ := b.restrict_complement k (U := U.val) (V := V.val) (Y := Y)
    (disjoint_iff.mpr (congrArg Subtype.val k'.inf_eq_bot))
    (congrArg Subtype.val k'.sup_eq_top)
  exact ⟨c,t⟩

end Order
end
