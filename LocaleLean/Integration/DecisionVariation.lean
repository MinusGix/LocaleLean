/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.DecisionBoundary
import LocaleLean.Integration.BinaryOverlaps
import LocaleLean.Integration.RegularKernel

/-! # The part of an event boundary visible to an old decision -/

open Order LocaleLean.Integration
noncomputable section
namespace Order
variable {L M : Type*} [Coframe L] [Coframe M] {A B : L} {F : L → M}
namespace IntervalWitness
variable (e : Set.Icc A ⊤ ≃o M) (b : ComplementedBasis L)
  (j : Frame.IsLindelof Lᵒᵈ) (r : IsRare A)
local notation "q" => quotient (le_top (a := A)) e
local notation "h" => coframe (le_top (a := A)) e
variable {c : Clopen M} {R : L}
include b r

theorem old_iff (v : ￢￢R = R) (u : q R = c.elt) :
    c ∈ decisions e ↔ IsComplemented R := by
  constructor
  · rintro ⟨d,w⟩
    have y : q R = q d.elt := u.trans (congrArg Clopen.elt w.symm)
    have l : R ≤ d.elt := by
      rw [← v]
      refine le_trans (b.regular_le.mpr ?_) hnot_hnot_le
      rintro x t ⟨z,k⟩
      exact (below_projected e r ⟨_,_,k⟩ d.elt).mp (((h).mono t).trans y.le)
    rw [l.antisymm ((below_projected e r d R).mp y.ge)]
    exact ⟨_,d.isCompl'⟩
  rintro ⟨z,k⟩
  exact ⟨⟨_,_,k⟩,Clopen.ext u⟩

theorem variation (v : ￢￢R = R) (u : q R = c.elt) (d : Clopen L) :
    c ⊓ (h).clopenHom d ∈ decisions e ↔ R ⊓ ￢R ⊓ d.elt = ⊥ := by
  have k : IsComplemented d.elt := ⟨_,d.isCompl'⟩
  have w := boundary_on_cut v (hnot_hnot_hnot R) (rare_boundary R) k
    (by rw [sup_hnot_self]; exact le_top)
  rw [w,regular_cut v k,inf_comm (￢_)]
  have t : q (R ⊓ d.elt) = (c ⊓ (h).clopenHom d).elt := by
    rw [(h).map_inf,u]
    rfl
  rw [old_iff e b r (regular_cut v k) t]
  refine ⟨?_,fun o => ⟨_,IsCompl.of_eq o (sup_hnot_self _)⟩⟩
  rintro ⟨z,l⟩
  rw [l.hnot_eq,l.inf_eq_bot]

end IntervalWitness
end Order
end
