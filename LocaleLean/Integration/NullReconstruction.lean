/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.NullPieces
import LocaleLean.SigmaSublocale.Reconstruction

/-! # Reconstructing sublocales from the order of the null pieces

For any σ-valuation on a countably based σ-frame the null poset
reconstructs the interval below the join of all null pieces. On the
random fair-coin locale this is the entire lattice.
-/

open Order SigmaCompleteLattice

namespace SigmaValuation
variable {X : Type*} [SigmaFrame X] (μ : SigmaValuation X)

/-- All null pieces, ordered by sublocale inclusion. -/
def nullPieces : Set (SigmaSublocale X) := {N | μ.outerSub N = 0}

theorem nullPieces_lower : IsLowerSet μ.nullPieces :=
  fun _ _ le h => le_zero_iff.mp ((μ.outerSub_mono le).trans (le_of_eq h))

theorem nullPieces_closed (S : Set (SigmaSublocale X)) (sub : S ⊆ μ.nullPieces)
    (ct : S.Countable) : sSup S ∈ μ.nullPieces := by
  rcases S.eq_empty_or_nonempty with rfl | ne
  · rw [sSup_empty]
    exact μ.outerSub_bot
  obtain ⟨f, rfl⟩ := ct.exists_eq_range ne
  change μ.outerSub (SigmaSublocale.sSup (Set.range f)) = 0
  rw [← SigmaSublocale.iSup_eq_sSup]
  exact outerSub_iSup_null (fun i => sub (Set.mem_range_self i))

/-- The reconstruction for mixed spaces, including purely atomic laws. -/
noncomputable def nullIntervalIso (basis : SigmaFrame.HasCountableBasis X) :
    Set.Iic (sSup μ.nullPieces) ≃o BoundedJoinIdeal μ.nullPieces :=
  BoundedJoinIdeal.intervalIso basis.generated μ.nullPieces_lower μ.nullPieces_closed

/-- The exact obstruction to recovering the entire lattice by traces. -/
theorem null_cover_iff (basis : SigmaFrame.HasCountableBasis X) :
    sSup μ.nullPieces = ⊤ ↔
      ∀ u : X, μ.outerSub (clearCongr (SigmaIdeal.principal u)) = 0 := by
  constructor
  · intro h u
    obtain ⟨T, sub, ct, le⟩ := SigmaSublocale.clear_principal_countable basis u
      μ.nullPieces (by rw [h]; exact le_top)
    exact μ.nullPieces_lower le (μ.nullPieces_closed T sub ct)
  intro h
  exact top_unique (SigmaSublocale.le_of_clear_principal_le basis fun u _ =>
    le_sSup (show clearCongr (SigmaIdeal.principal u) ∈ μ.nullPieces from h u))

end SigmaValuation

namespace CantorSpace.NullPieces

theorem stream_basis : SigmaFrame.HasCountableBasis (TopologicalSpace.Opens (ℕ → Bool)) := by
  obtain ⟨e, he⟩ := exists_surjective_nat (Σ n : ℕ, Fin n → Bool)
  refine ⟨fun i => (prefixCylinder (e i).2).elt, ?_⟩
  intro a u h
  obtain ⟨C, rfl, hc⟩ := prefix_cover a
  apply σSup_le
  intro i
  rcases hc i with hi | ⟨n, w, hi⟩
  · rw [hi]
    exact bot_le (α := TopologicalSpace.Opens (ℕ → Bool))
  obtain ⟨j, hj⟩ := he ⟨n, w⟩
  have hj' := h j
  dsimp only at hj'
  rw [hj] at hj'
  rw [hi]
  apply hj'
  simpa only [hi] using le_σSup (fun k => (C k).elt) i

theorem randomMap_surjective : Function.Surjective randomMap := by
  intro u
  induction u using SigmaSublocale.Quotient.inductionOn
  exact ⟨_,rfl⟩

theorem random_basis : SigmaFrame.HasCountableBasis RandomOpens :=
  stream_basis.image randomMap randomMap_surjective

/-- This type, with just its order, is the input to the reconstruction. -/
abbrev Piece := ↥randomValuation.nullPieces

/-- All and only the lower families closed under existing joins occur. -/
noncomputable def reconstruction :
    SigmaSublocale RandomOpens ≃o BoundedJoinIdeal Piece :=
  BoundedJoinIdeal.orderIso random_basis.generated randomValuation.nullPieces_lower
    randomValuation.nullPieces_closed all_null_join_top

@[simp] theorem mem_reconstruction (A : SigmaSublocale RandomOpens) (N : Piece) :
    N ∈ (reconstruction A).val ↔ N.val ≤ A := Iff.rfl

theorem reconstruction_symm (I : BoundedJoinIdeal Piece) :
    reconstruction.symm I = sSup (Subtype.val '' I.val) := rfl

/-- Every symmetry of the null order acts on all sublocales. -/
noncomputable def extend (e : Piece ≃o Piece) :
    SigmaSublocale RandomOpens ≃o SigmaSublocale RandomOpens :=
  (reconstruction.trans (BoundedJoinIdeal.congr e)).trans reconstruction.symm

@[simp] theorem extend_piece (e : Piece ≃o Piece) (N : Piece) :
    extend e N.val = (e N).val := by
  apply reconstruction.injective
  change reconstruction (reconstruction.symm _) = _
  rw [OrderIso.apply_symm_apply]
  apply Subtype.ext
  ext M
  change e.symm M ≤ N ↔ M ≤ e N
  exact e.symm_apply_le

theorem extend_unique (e : Piece ≃o Piece)
    (f : SigmaSublocale RandomOpens ≃o SigmaSublocale RandomOpens)
    (hf : ∀ N : Piece, f N.val = (e N).val) : f = extend e := by
  apply OrderIso.ext
  funext A
  rw [← join_null A]
  change f (sSup _) = extend e (sSup _)
  rw [OrderIso.map_sSup, OrderIso.map_sSup]
  apply iSup_congr
  intro N
  apply iSup_congr
  intro h
  exact (hf ⟨N, h.1⟩).trans (extend_piece e ⟨N, h.1⟩).symm

end CantorSpace.NullPieces
