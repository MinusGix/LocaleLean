/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/

import LocaleLean.Integration.NullObstructions

/-! # The two carriers of a decision

The intersection of the carriers of opposite answers detects
whether one positive observation alone defines a fitted refinement.
The test is local in the event and the carrier intersection is
always null. The same intersection governs uniqueness of the
priority task with a prescribed obstruction.
-/

namespace LocaleLean.Integration.EventTask
open SigmaValuation Conditioning TailLaw
open SigmaSublocale (IsFitted)
noncomputable section
universe u
variable {X B : Type u} [SigmaFrame X] [SigmaFrame B] {b : X →σ B}
  {A E D : B}

theorem obstruction_decide (c : IsCompl A E) :
    obstruction b (decideEvent A) D = carrier b (D ⊓ A) ⊓ carrier b (D ⊓ E) := by
  have left : A ∈ decideEvent A := .inl le_rfl
  have right : E ∈ decideEvent A := .inr c.symm.disjoint
  refine le_antisymm (le_inf (obstruction_le right c.symm) (obstruction_le left c)) ?_
  apply le_obstruction.mpr
  rintro F (yes | no) K d
  · exact inf_le_right.trans (carrier.mono
      (inf_le_inf_left _ (d.disjoint_left_iff.mp (c.symm.disjoint.mono_right yes))))
  exact inf_le_left.trans (carrier.mono (inf_le_inf_left _ (d.disjoint_left_iff.mp no.symm)))

theorem disjoint_carriers_iff {ν : SigmaValuation B} (faith : Random.IsFaithful ν)
    (bool : ComplementedLattice B) (c : IsCompl A E) :
    Disjoint (carrier b A) (carrier b E) ↔ SimpleExtension.Resolvable b A := by
  have p : ⊥ ∈ decideEvent A := .inl bot_le
  have h := resolution_iff_empty (D := ⊤) (b := b) faith bool p
  rw [obstruction_decide c, top_inf_eq, top_inf_eq, ← disjoint_iff] at h
  rw [← h, ← resolution_decide, eq_top_iff]
  exact ⟨fun m _ _ => (resolution b _).lower le_top m,
    fun le => le (show ⊤ ∈ (⊤ : LowerSet B) from trivial)⟩

theorem unique_intervals_iff {ν : SigmaValuation B} (faith : Random.IsFaithful ν)
    (bool : ComplementedLattice B) :
    (∀ Z ≤ carrier b ⊤, avoids b Z = outside b Z) ↔
    ∀ A, SimpleExtension.Resolvable b A := by
  constructor
  · intro h A
    obtain ⟨E, c⟩ := bool.exists_isCompl A
    apply (disjoint_carriers_iff faith bool c).mp
    change A ∈ avoids b (carrier b E)
    rw [h _ (carrier.mono le_top), mem_outside c]
  intro h Z le
  apply le_antisymm (avoids_le_outside bool le)
  intro A good
  obtain ⟨E, c⟩ := bool.exists_isCompl A
  exact ((disjoint_carriers_iff faith bool c).mpr (h A)).mono_right
    ((mem_outside c).mp good)

variable {μ : SigmaValuation X} [IsFiniteValuation μ] {fit : IsFitted X}
local notation "J" => embed μ fit

theorem fitted_iff_disjoint {A E : Hull μ fit} (c : IsCompl A E) :
    Refinement μ fit (SimpleExtension.reports J A) ↔
      Disjoint (carrier J A) (carrier J E) :=
  (SimpleExtension.fitted_iff fit A).trans
    (disjoint_carriers_iff (faithful μ fit) (hull_boolean fit) c).symm

theorem unique_obstructions_iff :
    (∀ Z ≤ Random.ran μ, avoids J Z = outside J Z) ↔
    ∀ A, Refinement μ fit (SimpleExtension.reports J A) := by
  rw [← eventOf.carrier_top (fit := fit),
    unique_intervals_iff (faithful μ fit) (hull_boolean fit)]
  exact forall_congr' fun A => (SimpleExtension.fitted_iff fit A).symm

end
end LocaleLean.Integration.EventTask
