/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.CountableRemoval
import LocaleLean.Integration.NullReconstruction
import LocaleLean.SigmaSublocale.MeetBasis

/-! # Exact exceptions are intrinsic to the null order

A null Gδ can be recognized even before reconstructing the lattice.
Use only nonempty families, since the null poset need not have a top.
-/

namespace SigmaSublocale
variable {X : Type*} [SigmaFrame X]

/-- Countable meets of opens are Lindelöf elements of the dual frame. -/
theorem IsGDelta.dual_lindelof {Z : SigmaSublocale X} (g : IsGDelta Z) :
    Frame.IsLindelofElem (OrderDual.toDual Z) := by
  obtain ⟨U, rfl⟩ := g
  have e : OrderDual.toDual (SigmaSublocale.iInf (fun n => openSub (U n))) =
      ⨆ n, OrderDual.toDual (openSub (U n)) := by
    rw [SigmaSublocale.iInf_eq_sInf]
    rfl
  rw [e]
  exact Frame.IsLindelofElem.σSup _ (fun n =>
    Frame.IsLindelofElem.of_isCompl_of_isLindelof (openSub_isCompl_closedSub (U n)).dual
      isLindelof_sigmaSublocale_dual)

/-- On a fitted base all Gδ regions, including the positive ones,
can be read from the abstract lattice. -/
theorem gdelta_iff_dual_lindelof (fit : IsFitted X) (Z : SigmaSublocale X) :
    IsGDelta Z ↔ Frame.IsLindelofElem (OrderDual.toDual Z) := by
  refine ⟨fun g => g.dual_lindelof, fun h => ?_⟩
  let S := {W | ∃ u, Z ≤ openSub u ∧ W = openSub u}
  have eq : Z = sInf S := isFitted_iff_eq_sInf.mp fit Z
  obtain ⟨T, sub, ct, cov⟩ := h (show Set (SigmaSublocale X)ᵒᵈ from S) eq.ge
  let R : Set (SigmaSublocale X) := T
  have incl : insert ⊤ R ⊆ S :=
    Set.insert_subset ⟨⊤, by rw [openSub_top]; exact le_top, openSub_top.symm⟩ sub
  obtain ⟨f, hf⟩ := ((show R.Countable from ct).insert ⊤).exists_eq_range (Set.insert_nonempty _ _)
  have mem (i) : f i ∈ S := incl (by rw [hf]; exact Set.mem_range_self _)
  choose u hu he using mem
  refine ⟨u, le_antisymm (le_iInf _ _ hu) (le_trans ?_ (show sInf R ≤ Z from cov))⟩
  apply le_sInf
  intro W hw
  obtain ⟨i, rfl⟩ := (show W ∈ Set.range f by rw [← hf]; exact Set.mem_insert_of_mem _ hw)
  exact (iInf_le _ i).trans (he i).ge

theorem gdelta_of_complemented (fit : IsFitted X) {Z : SigmaSublocale X}
    (c : IsComplemented Z) : IsGDelta Z := by
  obtain ⟨_, h⟩ := c
  exact (gdelta_iff_dual_lindelof fit Z).mpr
    (Frame.IsLindelofElem.of_isCompl_of_isLindelof h.dual isLindelof_sigmaSublocale_dual)

theorem IsGDelta.meetWitness {P : Set (SigmaSublocale X)} (lower : IsLowerSet P)
    (Z : P) (g : IsGDelta Z.val) : Order.HasCountableMeetWitness Z :=
  dual_lindelof_meetWitness lower Z g.dual_lindelof

/-- Every null piece admits a null Gδ upper bound, on any σ-frame. -/
theorem null_gdelta_envelope (μ : SigmaValuation X) (Z : μ.nullPieces) :
    ∃ G : μ.nullPieces, Z ≤ G ∧ IsGDelta G.val := by
  obtain ⟨f, cost, sub⟩ := (LocaleLean.Integration.Conditioning.null_iff_infinite μ).mp Z.property
  exact ⟨⟨_, LocaleLean.Integration.outerSub_infiniteLocus μ cost⟩, sub,
    fun n => f.above n, rfl⟩

theorem null_lindelof_basis (μ : SigmaValuation X) :
    Order.MeetBasis {q : μ.nullPieces | Frame.IsLindelofElem (OrderDual.toDual q.val)} := by
  apply dual_lindelof_basis μ.nullPieces_lower
  intro p
  obtain ⟨q, le, g⟩ := null_gdelta_envelope μ p
  exact ⟨q,le,g.dual_lindelof⟩

/-- On every σ-frame the intrinsic test detects Lindelöf elements
of the congruence frame among the null pieces. -/
theorem null_lindelof_iff {μ : SigmaValuation X} (Z : μ.nullPieces) :
    Frame.IsLindelofElem (OrderDual.toDual Z.val) ↔ Order.HasCountableMeetWitness Z :=
  (null_lindelof_basis μ).mem_iff Z

/-- On a fitted base these are precisely the null Gδ regions. -/
theorem null_gdelta_iff {μ : SigmaValuation X} (fit : IsFitted X) (Z : μ.nullPieces) :
    IsGDelta Z.val ↔ Order.HasCountableMeetWitness Z :=
  (gdelta_iff_dual_lindelof fit _).trans (null_lindelof_iff Z)

end SigmaSublocale

namespace SigmaValuation
open SigmaSublocale Order
variable {X : Type*} [SigmaFrame X] (μ : SigmaValuation X)

/-- Null Gδ regions. In any fitted presentation they can be recognized
in the null order by the countable meet witness test. -/
def exactPieces : Set μ.nullPieces := {Z | IsGDelta Z.val}

theorem exactBasis (fit : IsFitted X) : MeetBasis μ.exactPieces := by
  have e : μ.exactPieces =
      {q : μ.nullPieces | Frame.IsLindelofElem (OrderDual.toDual q.val)} :=
    Set.ext fun q => gdelta_iff_dual_lindelof fit q.val
  rw [e]
  exact null_lindelof_basis μ

/-- Reconstruct even the null regions containing no nonempty exact piece
by looking at their exact upper bounds. -/
noncomputable def exactReconstruction (fit : IsFitted X) :
    ↥μ.nullPieces ≃o SigmaFilter μ.exactPieces :=
  (μ.exactBasis fit).orderIso

theorem mem_exactReconstruction (fit : IsFitted X) (N : μ.nullPieces) (G : μ.exactPieces) :
    G ∈ (μ.exactReconstruction fit N).val ↔ N ≤ G.val := Iff.rfl

/-- The smaller order has exactly the same symmetries and isomorphisms. -/
noncomputable def exactIsoEquiv {Y : Type*} [SigmaFrame Y]
    (ν : SigmaValuation Y) (fit : IsFitted X) (fy : IsFitted Y) :
    (↥μ.exactPieces ≃o ↥ν.exactPieces) ≃ (↥μ.nullPieces ≃o ↥ν.nullPieces) :=
  (μ.exactBasis fit).isoEquiv (ν.exactBasis fy)

end SigmaValuation

namespace CantorSpace.NullPieces
open Order NoAlarm

abbrev Exact := ↥(randomValuation.exactPieces)

noncomputable def exactEnvelope (p : Piece) : Exact :=
  let h := SigmaSublocale.null_gdelta_envelope randomValuation p
  ⟨h.choose, h.choose_spec.2⟩

theorem le_exactEnvelope (p : Piece) : p ≤ (exactEnvelope p).val :=
  (SigmaSublocale.null_gdelta_envelope randomValuation p).choose_spec.1

/-- The entire sublocale lattice reconstructed from the order of
exactly isolable exceptions alone. -/
noncomputable def fromExact : SigmaSublocale RandomOpens ≃o
    BoundedJoinIdeal (SigmaFilter randomValuation.exactPieces) :=
  reconstruction.trans
    (BoundedJoinIdeal.congr (randomValuation.exactReconstruction random_fitted))

theorem fromExact_apply (A : SigmaSublocale RandomOpens) (N : Piece) :
    randomValuation.exactReconstruction random_fitted N ∈ (fromExact A).val ↔ N.val ≤ A := by
  let e := randomValuation.exactReconstruction random_fitted
  change e.symm (e N) ∈ (reconstruction A).val ↔ _
  rw [e.symm_apply_apply, mem_reconstruction]

end CantorSpace.NullPieces
