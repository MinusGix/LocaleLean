/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.QuotientCoframe
import LocaleLean.Integration.RegularKernel
import LocaleLean.Integration.PartitionMaps

/-! # When a coframe quotient induces the same complemented order

Reflection of top gives an order embedding on the complemented
elements. For a surjection it also preserves co-Heyting negation.
Exactly the disappearance of a nonempty overlap of a regular element
and its supplement can then create a new complement.
-/

open LocaleLean.Integration
noncomputable section
namespace Order
variable {L M : Type*} [Coframe L] [Coframe M] {F : L → M}
open IsCoframeMap

/-- The two sides of each regular decision retain any nonempty overlap. -/
def ReflectsBoundaries {K : Type*} [Bot K] (F : L → K) : Prop :=
  ∀ x, F (￢x ⊓ ￢￢x) = ⊥ → ￢x ⊓ ￢￢x = ⊥

namespace IsCoframeMap
variable (m : IsCoframeMap F) (o : Function.Surjective F) (t : support F = ⊤)

def clopens (m : IsCoframeMap F) (x : Clopen L) : Clopen M :=
  ⟨_,_,m.isCompl x.isCompl'⟩

theorem clopens_elt (x : Clopen L) : (m.clopens x).elt = F x.elt := rfl

include m t in
theorem reflects_top (x : L) : F x = ⊤ ↔ x = ⊤ := by
  rw [← m.support_le,t,top_le_iff]

include m t in
theorem reflects_clopens (x y : Clopen L) : m.clopens x ≤ m.clopens y ↔ x ≤ y := by
  change F x.elt ≤ F y.elt ↔ x.elt ≤ y.elt
  rw [(m.isCompl x.isCompl').left_le_iff,x.isCompl'.left_le_iff,
    codisjoint_iff,codisjoint_iff,← m.map_sup,m.reflects_top t]

include m o t in
theorem map_hnot (x : L) : F (￢x) = ￢(F x) := by
  have iff (y : M) : F (￢x) ≤ y ↔ ￢(F x) ≤ y := by
    obtain ⟨z,rfl⟩ := o y
    rw [hnot_le_iff_codisjoint_right,codisjoint_iff,← m.map_sup,m.reflects_top t]
    refine ⟨fun h => ?_,fun h => m.mono (hnot_le_iff_codisjoint_right.mpr
      (codisjoint_iff.mpr h))⟩
    apply (m.reflects_top t _).mp
    rw [m.map_sup]
    exact top_unique (m.map_top.ge.trans
      ((m.mono (sup_hnot_self x).ge).trans (by rw [m.map_sup]; exact sup_le_sup le_rfl h)))
  exact le_antisymm ((iff _).mpr le_rfl) ((iff _).mp le_rfl)

include m o t in
theorem onto_clopens (r : ReflectsBoundaries F) : Function.Surjective m.clopens := by
  intro y
  obtain ⟨x,e⟩ := o y.elt
  have a : F (￢x) = y.compl := by rw [m.map_hnot o t,e,y.isCompl'.hnot_eq]
  have b : F (￢￢x) = y.elt := by rw [m.map_hnot o t,a,y.isCompl'.symm.hnot_eq]
  have c : IsCompl (￢￢x) (￢x) := by
    apply IsCompl.of_eq _ (hnot_sup_self _)
    rw [inf_comm]
    exact r x (by rw [m.map_inf,a,b,y.isCompl'.symm.inf_eq_bot])
  exact ⟨⟨_,_,c⟩,Clopen.ext b⟩

include m t in
theorem boundaries_of_onto (s : Function.Surjective m.clopens) : ReflectsBoundaries F := by
  intro x h
  have k : IsCompl (F (￢x)) (F (￢￢x)) :=
    IsCompl.of_eq ((m.map_inf _ _).symm.trans h)
      (by rw [← m.map_sup,sup_hnot_self,m.map_top])
  obtain ⟨c,l⟩ := s ⟨_,_,k⟩
  have a : F c.elt = F (￢x) := congrArg Clopen.elt l
  have b : F c.compl = F (￢￢x) := congrArg Clopen.compl l
  have p : ￢x ≤ c.elt := hnot_le_iff_codisjoint_right.mpr (codisjoint_iff.mpr
    ((m.reflects_top t _).mp (by rw [m.map_sup,a,← m.map_sup,sup_hnot_self,m.map_top])))
  have q : ￢￢x ≤ c.compl := hnot_le_iff_codisjoint_right.mpr (codisjoint_iff.mpr
    ((m.reflects_top t _).mp (by rw [m.map_sup,b,k.sup_eq_top])))
  exact (c.isCompl'.disjoint.mono p q).eq_bot

include o t in
theorem clopens_iff : Function.Surjective m.clopens ↔ ReflectsBoundaries F :=
  ⟨m.boundaries_of_onto t,m.onto_clopens o t⟩

def clopenIso (m : IsCoframeMap F) (o : Function.Surjective F) (t : support F = ⊤)
    (r : ReflectsBoundaries F) : Clopen L ≃o Clopen M :=
  OrderIso.ofSurjective (OrderEmbedding.ofMapLEIff m.clopens (m.reflects_clopens t))
    (m.onto_clopens o t r)

theorem clopenIso_elt (r : ReflectsBoundaries F) (x : Clopen L) :
    (m.clopenIso o t r x).elt = F x.elt := rfl

end IsCoframeMap
end Order
end
