/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.AvoidMeets

/-! # Regular intersections survive coframe retractions

For a coframe embedding with a coframe left inverse, the regular
part of the image of a regular element maps back to that element.
Any regular intersection lifts to one below its image, with the
same number of factors.
-/

open Order
noncomputable section
namespace Order
variable {L M : Type*} [Coframe L] [Coframe M] {A B R S T U V : L} {W : M}

namespace IsCoframeMap
variable {F : L → M} {G : M → L} {ι : Type*}
  (m : IsCoframeMap F) (n : IsCoframeMap G) (h : Function.LeftInverse G F)

include m in
theorem hnot_le_map (x : L) : ￢(F x) ≤ F (￢x) := by
  rw [hnot_le_iff_codisjoint_right,codisjoint_iff,← m.map_sup,sup_hnot_self,m.map_top]

include m n h

theorem retract_regular (r : ￢￢R = R) : G (￢￢(F R)) = R := by
  refine le_antisymm ((n.mono hnot_hnot_le).trans (h R).le) (r.ge.trans ?_)
  have k : G (￢(F R)) ≤ ￢R := (n.mono (m.hnot_le_map _)).trans (h _).le
  exact (hnot_le_hnot k).trans (n.hnot_le_map _)

theorem retract_meet (r : RegularMeet ι T) :
    ∃ W ≤ F T, RegularMeet ι W ∧ G W = T := by
  obtain ⟨x,k,rfl⟩ := r
  refine ⟨⨅ i, ￢￢(F (x i)),?_,⟨_,fun _ => hnot_hnot_hnot _,rfl⟩,?_⟩
  · rw [m.map_iInf]
    exact iInf_mono fun _ => hnot_hnot_le
  rw [n.map_iInf]
  exact iInf_congr fun i => retract_regular m n h (k i)

theorem reflect_without (w : F T ∈ withoutMeets ι M) : T ∈ withoutMeets ι L := by
  intro A l k
  obtain ⟨W,i,j,a⟩ := retract_meet m n h k
  rw [← a,w _ (i.trans (m.mono l)) j,n.map_bot]

end IsCoframeMap
end Order
end
