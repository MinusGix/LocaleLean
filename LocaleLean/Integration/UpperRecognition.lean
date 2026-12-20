/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.UpperMarkings

/-! # Recognizing whether all decisions can come from the ambient order

On a given upper interval only the isomorphism type of the
complemented order matters for this question. For general coframes
there are two additional tests intrinsic to the proposed interval.
-/

open Order LocaleLean.Integration
noncomputable section
namespace Order
variable {L M : Type*} [Coframe L] [Coframe M] {A B : L} {F : L → M}
open IntervalWitness
variable {D E : Set (Clopen M)} (b : ComplementedBasis L)
  (j : Frame.IsLindelof Lᵒᵈ) (v : CountableHitTests L)

theorem BooleanCopy.univ_iff :
    BooleanCopy L (Set.univ : Set (Clopen M)) ↔ Nonempty (Clopen L ≃o Clopen M) := by
  constructor
  · rintro ⟨g,i,k⟩
    exact ⟨OrderIso.ofSurjective (OrderEmbedding.ofMapLEIff g
      (fun _ _ => DecisionBasis.reflects i)) (Set.range_eq_univ.mp k)⟩
  rintro ⟨g⟩
  exact ⟨isoBoolean g,g.injective,Set.range_eq_univ.mpr g.surjective⟩

theorem IntervalWitness.full_iff (e : Set.Icc A ⊤ ≃o M) (r : IsRare A) :
    decisions e = Set.univ ↔ NoBoundary A := by
  rw [decisions,Set.range_eq_univ,(coframe le_top e).clopens_iff (onto le_top e)
    (upper_support e r)]
  exact ⟨fun h x l => h x ((upper_kill e _).mpr l),upper_boundaries e⟩

theorem Markings.full :
    Set.univ ∈ Markings L M ↔
      ∃ A : L, IsRare A ∧ NoBoundary A ∧ Nonempty (Set.Icc A ⊤ ≃o M) := by
  constructor
  · rintro ⟨A,r,e,k⟩
    exact ⟨A,r,(full_iff e r).mp k,⟨e⟩⟩
  rintro ⟨A,r,n,⟨e⟩⟩
  exact ⟨A,r,e,(full_iff e r).mpr n⟩

include b j v in
theorem Markings.recognize :
    (∃ A : L, IsRare A ∧ NoBoundary A ∧ Nonempty (Set.Icc A ⊤ ≃o M)) ↔
      CountableHitTests M ∧ DecisionBasis (Set.univ : Set (Clopen M)) ∧
        Nonempty (Clopen L ≃o Clopen M) := by
  rw [← full,classify b j v,BooleanCopy.univ_iff]

end Order
end
