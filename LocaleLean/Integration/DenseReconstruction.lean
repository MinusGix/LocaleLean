/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.NullSupersets
import LocaleLean.Integration.ObservableClassification
import LocaleLean.Integration.BeyondGDelta

/-! # Recovering all regions from the dense exact exceptions

The input order has no least element. Its countably complete filters
recover the dense nulls. Bounded-join ideals then give the upper
interval of the smallest dense sublocale. Completing the complemented
elements recovers all regions and identifies the smallest dense one.
-/

open Order SigmaSublocale LocaleLean.Integration SigmaValuation
noncomputable section
namespace SigmaValuation
variable {X : Type*} [SigmaFrame X] (μ : SigmaValuation X)
local notation "L" => SigmaSublocale X
local notation "D" => (densestSub : SigmaSublocale X)

abbrev densePieces := μ.nullAbove D

abbrev denseExact := μ.exactAbove D

theorem mem_densePieces (p : μ.nullPieces) : p ∈ μ.densePieces ↔ IsDense p.val :=
  ⟨fun l => IsDense.mono l densestSub_isDense,le_densestSub⟩

theorem mem_denseExact (p : μ.exactPieces) : p ∈ μ.denseExact ↔ IsDense p.val.val :=
  μ.mem_densePieces p.val

theorem densest_countable (b : SigmaFrame.HasCountableBasis X) : HasCountableSubcover D := by
  simpa only [SigmaIdeal.principal_bot,clearCongr_bot] using clear_principal_countable b ⊥

end SigmaValuation

namespace CantorSpace.NullPieces
open NoAlarm UpperRecovery
local notation "X" => RandomOpens
local notation "L" => SigmaSublocale RandomOpens
local notation "D" => (densestSub : SigmaSublocale RandomOpens)
local notation "μ" => randomValuation

theorem densest_avoids_pairs : D ∈ withoutMeets Bool L :=
  covered μ randomValuation_faithful random_clopen_cover no_atoms random_basis
    (densest_countable random_basis) le_rfl

abbrev DensePiece := ↥(μ).densePieces

abbrev DenseExact := ↥(μ).denseExact

def fromDenseNull : L ≃o PartitionCompletion (BoundedJoinIdeal DensePiece) :=
  fromNullAbove μ randomValuation_faithful random_clopen_cover no_atoms random_basis
    densest_avoids_pairs

def fromDenseExact :
    L ≃o PartitionCompletion (BoundedJoinIdeal (SigmaFilter DenseExact)) :=
  fromExactAbove μ randomValuation_faithful random_clopen_cover no_atoms random_basis
    densest_avoids_pairs

theorem fromDenseNull_mark :
    IsGreatest {z | PartitionCompletion.evaluate z = ⊥} (fromDenseNull D) :=
  mark random_basis densest_avoids_pairs
    (ideals μ random_clopen_cover no_atoms random_basis
    densest_null)

theorem fromDenseExact_mark :
    IsGreatest {z | PartitionCompletion.evaluate z = ⊥} (fromDenseExact D) :=
  mark random_basis densest_avoids_pairs
    (filters μ random_clopen_cover no_atoms random_basis
    densest_null)

theorem densest_no_tests : ¬ RelativeTests D ⊤ :=
  fun h => densest_not_gdelta ((tests_top random_fitted _).mp h)

theorem denseExact_no_least : ¬ ∃ z : DenseExact, ∀ w, z ≤ w := by
  rintro ⟨z,h⟩
  let e := (μ).aboveExactIso densest_null random_fitted
  exact densest_no_tests (((μ).relativeExact_least le_top).mp
    ⟨e.symm z,fun w => e.symm_apply_le.mpr (h _)⟩)

theorem dense_not_null_order {Y : Type*} [SigmaFrame Y] (ν : SigmaValuation Y) :
    ¬ Nonempty (DensePiece ≃o ↥ν.nullPieces) := by
  rintro ⟨e⟩
  exact densest_no_tests ((μ).samePrice_nulls_necessary (((μ).aboveIso densest_null).trans e))

theorem dense_not_regions {Y : Type*} [SigmaFrame Y] :
    ¬ Nonempty (Set.Icc D ⊤ ≃o SigmaSublocale Y) := by
  rintro ⟨e⟩
  exact densest_no_tests ((IntervalWitness.of_iso e).tests (basis_regions X))

end CantorSpace.NullPieces
end
