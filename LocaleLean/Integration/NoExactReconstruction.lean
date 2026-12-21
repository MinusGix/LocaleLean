/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.BoundaryGeneration
import LocaleLean.Integration.CoinBands

/-! # Reconstruction using only regions without any nonempty exact part

Their bounded-join ideals give precisely the interval seen by the entire
null order. On random fair coins this is the full lattice. Every region is
the join of its intersections with boundaries of probability events.
-/

open LocaleLean.Integration Order
open SigmaSublocale (withoutExact withoutExact_lower withoutExact_closed)
noncomputable section

namespace SigmaValuation.FiniteLaw
variable {X : Type*} [SigmaFrame X] {μ : FiniteLaw X}
  (f : Random.IsFaithful μ.val) (base : ClopenGenerated X)
  (basis : SigmaFrame.HasCountableBasis X)

include f base basis

theorem boundary_withoutExact (U : Band X) : U.boundary ∈ withoutExact X :=
  fun _ l g => Band.boundary_no_gdelta
    (Band.controls_of_universal (UniversalExtension.fitted (Conditioning.fitted_of_clopens base)) f)
    base basis l g

theorem join_boundaries :
    (⨆ U : Band X, U.boundary) = sSup μ.val.nullPieces := by
  have fit := Conditioning.fitted_of_clopens base
  refine le_antisymm (iSup_le fun U => le_sSup (U.boundary_null f fit)) (sSup_le ?_)
  intro A n
  apply basis_regions
  rintro V ⟨C,h⟩ l
  apply h.le_left_iff.mpr
  rw [disjoint_iff]
  by_contra m
  have z := μ.val.nullPieces_lower (show A ⊓ C ≤ A from inf_le_left) n
  obtain ⟨U,t⟩ := Band.boundary_hits f basis ((Random.null_iff_rare μ.val fit f _).mp z) m
  exact t (h.symm.disjoint.mono inf_le_right ((le_iSup _ U).trans l))

theorem withoutExact_join : sSup (withoutExact X) = sSup μ.val.nullPieces := by
  have fit := Conditioning.fitted_of_clopens base
  refine le_antisymm (sSup_le_sSup fun T h => SigmaSublocale.NoGDeltaPart.null f fit h) ?_
  rw [← join_boundaries f base basis]
  exact iSup_le fun U => le_sSup (boundary_withoutExact f base basis U)

def withoutExactInterval (f : Random.IsFaithful μ.val) (base : ClopenGenerated X)
    (basis : SigmaFrame.HasCountableBasis X) :
    Set.Iic (sSup μ.val.nullPieces) ≃o BoundedJoinIdeal (withoutExact X) := by
  rw [← withoutExact_join f base basis]
  exact BoundedJoinIdeal.intervalIso basis.generated (withoutExact_lower X)
    (withoutExact_closed base basis f)

def withoutExactIso (f : Random.IsFaithful μ.val) (base : ClopenGenerated X)
    (basis : SigmaFrame.HasCountableBasis X) (cover : sSup μ.val.nullPieces = ⊤) :
    SigmaSublocale X ≃o BoundedJoinIdeal (withoutExact X) :=
  BoundedJoinIdeal.orderIso basis.generated (withoutExact_lower X)
    (withoutExact_closed base basis f) ((withoutExact_join f base basis).trans cover)

end SigmaValuation.FiniteLaw

namespace CantorSpace.NullPieces
open SigmaValuation NoAlarm ProbabilityAlgebra
local notation "X" => RandomOpens
local notation "L" => SigmaSublocale X

/-- The input is only this poset, with bottom. -/
abbrev NoExactPiece := ↥(withoutExact X)

theorem noExact_null (T : NoExactPiece) : randomValuation.outerSub T.val = 0 :=
  SigmaSublocale.NoGDeltaPart.null randomValuation_faithful random_fitted T.property

def fromNoExact : L ≃o BoundedJoinIdeal NoExactPiece :=
  FiniteLaw.withoutExactIso (μ := fair.finite) strict random_clopen_cover random_basis
    all_null_join_top

theorem fromNoExact_apply (A : L) (T : NoExactPiece) : T ∈ (fromNoExact A).val ↔ T.val ≤ A :=
  Iff.rfl

theorem boundary_decomposition (A : L) :
    (⨆ U : FiniteLaw.Band X, A ⊓ U.boundary) = A :=
  FiniteLaw.Band.boundary_cuts (μ := fair.finite) strict random_basis random_fitted
    (randomValuation.nullDetects_of_cover random_basis.generated all_null_join_top) A

theorem boundary_no_exact (U : FiniteLaw.Band X) :
    U.boundary ∈ withoutExact X :=
  FiniteLaw.boundary_withoutExact (μ := fair.finite) strict random_clopen_cover random_basis U

end CantorSpace.NullPieces
end
