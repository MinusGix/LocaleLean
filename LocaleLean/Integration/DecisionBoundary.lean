/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.UpperMarkings

/-! # Reading whole event boundaries from projected decisions

In an upper interval over a rare element each complemented decision
represents a unique regular element. Its lower cut among the old
decisions identifies that element.
-/

open Order LocaleLean.Integration
noncomputable section
namespace Order
variable {L M : Type*} [Coframe L] [Coframe M] {A B : L} {F : L → M}
namespace IntervalWitness
variable (e : Set.Icc A ⊤ ≃o M) (b : ComplementedBasis L)
  (j : Frame.IsLindelof Lᵒᵈ) (r : IsRare A)
local notation "q" => quotient (le_top (a := A)) e
local notation "h" => coframe (le_top (a := A)) e

include r in
theorem regular_lift (c : Clopen M) :
    ∃ R : L, ￢￢R = R ∧ R ⊓ ￢R ≤ A ∧ q R = c.elt := by
  obtain ⟨x,w⟩ := onto le_top e c.elt
  have l := (h).map_hnot (onto le_top e) (upper_support e r)
  have s : q (￢x) = c.compl := by rw [l,w,c.isCompl'.hnot_eq]
  have t : q (￢￢x) = c.elt := by rw [l,s,c.isCompl'.symm.hnot_eq]
  refine ⟨_,hnot_hnot_hnot _,(upper_kill e _).mp ?_,t⟩
  rw [(h).map_inf,hnot_hnot_hnot,t,s,c.isCompl'.inf_eq_bot]

include r in
theorem below_projected (c : Clopen L) (R : L) : q c.elt ≤ q R ↔ c.elt ≤ R := by
  refine ⟨fun k => ?_,fun l => (h).mono l⟩
  apply c.isCompl'.left_le_iff.mpr
  apply codisjoint_iff.mpr
  apply ((h).reflects_top (upper_support e r) _).mp
  rw [(h).map_sup]
  exact top_unique (((h).isCompl c.isCompl').sup_eq_top.ge.trans (sup_le_sup k le_rfl))

include e b r in
/-- Membership of a whole boundary is detectable by a cut of marked lower bounds. -/
theorem boundary_iff_code {R : L} (v : ￢￢R = R) :
    R ⊓ ￢R ≤ A ↔ ∃ c : Clopen M, ∀ a : Clopen L,
      (h).clopens a ≤ c ↔ a.elt ≤ R := by
  constructor
  · intro k
    have l : IsCompl (q R) (q (￢R)) := IsCompl.of_eq
      (((h).map_inf _ _).symm.trans ((upper_kill e _).mpr k))
      (by rw [← (h).map_sup,sup_hnot_self,(h).map_top])
    exact ⟨⟨_,_,l⟩,fun a => below_projected e r a R⟩
  rintro ⟨c,t⟩
  obtain ⟨S,u,d,w⟩ := regular_lift e r c
  have i (a : Clopen L) : a.elt ≤ R ↔ a.elt ≤ S := by
    rw [← t]
    change q a.elt ≤ c.elt ↔ _
    rw [← w,below_projected e r]
  have eq : R = S := by
    apply le_antisymm
    · rw [← v,← u]
      exact b.regular_le.mpr (by rintro z h' ⟨p,k⟩; exact (i ⟨_,_,k⟩).mp h')
    rw [← v,← u]
    exact b.regular_le.mpr (by rintro z h' ⟨p,k⟩; exact (i ⟨_,_,k⟩).mpr h')
  rwa [eq]

end IntervalWitness
end Order
end
