/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.CoframeCodes

/-! # Reading whole boundaries after an unmarked Boolean isomorphism

The transported marking need not come from the given projection onto
the target. Its extension to a coframe map is enough to read the trace.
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
variable {N : Type*} [Coframe N]

/-- Which cuts of the source Boolean order are realized by single
decisions of the target, as read through a coframe map? -/
def trace (H : {F : L → N // IsCoframeMap F}) (R : L) : Prop :=
  ∃ c : Clopen N, ∀ a : Clopen L, H.property.clopens a ≤ c ↔ a.elt ≤ R

include e b r in
theorem copy_trace (m : CountableMeetsAt (⊥ : L)) (s : PartitionSound L)
    (t : PartitionSound N) (i : Clopen M ≃o Clopen N) :
    ∃ H : {F : L → N // IsCoframeMap F}, ∀ R, ￢￢R = R → (R ⊓ ￢R ≤ A ↔ trace H R) := by
  let f := (isoBoolean i).comp (h).clopenHom
  have p : PreservesPartitions (h).clopenHom :=
    RespectsCovers.partitions s ((h).respects (fun _ => rfl))
  have v : PreservesPartitions f := fun _ _ k => (p k).mapIso i
  obtain ⟨G,⟨l,d⟩,-⟩ := (partitions_iff_extends b m s t).mp v
  have z (a : Clopen L) : l.clopens a = i ((h).clopens a) := Clopen.ext (d a)
  refine ⟨⟨G,l⟩,fun R k => ?_⟩
  rw [boundary_iff_code e b r k,trace]
  constructor
  · rintro ⟨c,o⟩
    exact ⟨i c,fun a => (show l.clopens a ≤ i c ↔ _ from by
      rw [z,i.le_iff_le,o])⟩
  · rintro ⟨c,o⟩
    refine ⟨i.symm c,fun a => ?_⟩
    rw [← i.le_iff_le,i.apply_symm_apply,← z]
    exact o a

end IntervalWitness
end Order
end
