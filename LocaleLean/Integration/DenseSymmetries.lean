/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.DenseReconstruction
import LocaleLean.Integration.AboveSymmetries
import LocaleLean.Integration.NullSymmetry

/-! # The order of dense exceptions and the stabilizer of the densest part

Every isomorphism lifts. Even pointwise fixation of the entire lower
interval of the densest part, together with all prices, permits an
automorphism moving a clopen observation out of the observed family.
-/

open Order SigmaValuation SigmaSublocale LocaleLean.Integration
noncomputable section

namespace CantorSpace.NullPieces
open NoAlarm UpperRecovery
local notation "X" => RandomOpens
local notation "L" => SigmaSublocale RandomOpens
local notation "D" => (densestSub : SigmaSublocale RandomOpens)
local notation "μ" => randomValuation

abbrev FixD := {e : L ≃o L // e D = D}

def denseNullEquiv : (DensePiece ≃o DensePiece) ≃ FixD :=
  nullEquiv μ μ randomValuation_faithful random_clopen_cover no_atoms random_basis
    densest_avoids_pairs
    randomValuation_faithful random_clopen_cover no_atoms random_basis
    densest_avoids_pairs

def denseExactEquiv : (DenseExact ≃o DenseExact) ≃ FixD :=
  exactEquiv μ μ randomValuation_faithful random_clopen_cover no_atoms random_basis
    densest_avoids_pairs
    randomValuation_faithful random_clopen_cover no_atoms random_basis
    densest_avoids_pairs

theorem denseNullEquiv_apply (e : DensePiece ≃o DensePiece) (p : DensePiece) :
    (denseNullEquiv e).val p.val.val = (e p).val.val :=
  nullEquiv_apply μ μ randomValuation_faithful random_clopen_cover no_atoms random_basis
    densest_avoids_pairs
    randomValuation_faithful random_clopen_cover no_atoms random_basis
    densest_avoids_pairs e p

theorem denseExactEquiv_apply (e : DenseExact ≃o DenseExact) (p : DenseExact) :
    (denseExactEquiv e).val p.val.val.val = (e p).val.val.val :=
  exactEquiv_apply μ μ randomValuation_faithful random_clopen_cover no_atoms random_basis
    densest_avoids_pairs
    randomValuation_faithful random_clopen_cover no_atoms random_basis
    densest_avoids_pairs e p

open Toggle

theorem switch_fixes_below (m : Set ℕ) {Z : SigmaSublocale RandomOpens} (l : Z ≤ D) :
    switchOn m _ (quiet_fixed m) Z = Z := by
  apply fixes
  right
  have k : D ≤ openSub (quiet m) := by
    have e := (RegularAvoidance.clear_open_iff ⊥ (quiet m)).mpr
      (fun x h => (quiet_dense m x ((inf_comm _ _).trans (bot_unique h))).le)
    simpa only [SigmaIdeal.principal_bot,clearCongr_bot] using e
  exact (closedSub_isCompl_openSub _).disjoint.mono_right (l.trans k)

def switchExactDense (m : Set ℕ) : DenseExact ≃o DenseExact :=
  denseExactEquiv.symm ⟨switchOn m _ (quiet_fixed m),switch_fixes_below m le_rfl⟩

theorem switchExactDense_value (m : Set ℕ) :
    (denseExactEquiv (switchExactDense m)).val = switchOn m _ (quiet_fixed m) :=
  congrArg Subtype.val (denseExactEquiv.apply_symm_apply _)

theorem switchExactDense_mass (m : Set ℕ) (Z : L) :
    (μ).outerSub ((denseExactEquiv (switchExactDense m)).val Z) = (μ).outerSub Z := by
  rw [switchExactDense_value]
  exact mass _ _ _ _

theorem switchExactDense_moved (m : Set ℕ) (i : ℕ) :
    (∀ V, (denseExactEquiv (switchExactDense m)).val (openSub (bit i)) ≠ openSub V) ↔
      i ∈ m := by
  rw [switchExactDense_value]
  exact ⟨fun t => by_contra fun h => t _ (fixes_bit _ _ _ _ h),
    moves_bit _ _ (quiet_fixed m) (quiet_dense m) (quiet_proper m) i⟩

theorem switchExactDense_injective : Function.Injective switchExactDense := by
  intro m n e
  ext i
  rw [← switchExactDense_moved,← switchExactDense_moved,e]

end CantorSpace.NullPieces
end
