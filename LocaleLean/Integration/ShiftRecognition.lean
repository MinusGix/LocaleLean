/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.ErgodicRecognition
import LocaleLean.Integration.ExactPair

/-! # One automorphism of the exact-exception order selects the opens

Every nonzero power of the bilateral shift recognizes the clopen
observations and hence the observable logic. The recognition rule
uses only the order and that automorphism.
-/

open Order SigmaValuation SigmaSublocale SigmaCompleteLattice LocaleLean.Integration
noncomputable section
namespace CantorSpace.NullPieces
open NoAlarm Toggle
local notation "X" => RandomOpens
local notation "L" => SigmaSublocale X
local notation "μ" => randomValuation
namespace Coordinates
local notation "Ω" => (ℕ → Bool)
local notation "W" => ExactCompletion Exact

theorem perm_bijective (e : Equiv.Perm ℕ) : Function.Bijective (perm e) := by
  have a : Function.LeftInverse (perm e.symm) (perm e) := fun U => by
    rw [perm_comp,Equiv.self_trans_symm,perm_refl]
  have b : Function.RightInverse (perm e.symm) (perm e) := fun U => by
    rw [perm_comp,Equiv.symm_trans_self,perm_refl]
  exact ⟨a.injective,b.surjective⟩

theorem shift_ergodic {z : ℤ} (nz : z ≠ 0) : Observable.OpenErgodic (perm (translate z)) := by
  intro B le nzB
  have eq := randomValuation_faithful _ _ le (perm_price _ _)
  by_contra p
  obtain ⟨ν,r,_,n,k⟩ := tilt nzB p
  exact n (shift_law r nz (k _ eq))

theorem shift_clopens {z : ℤ} (nz : z ≠ 0) :
    InvariantTests (shift z) = observedClopens X :=
  recover_clopens random_fitted randomValuation_faithful random_basis
    (perm_bijective _) (shift_ergodic nz)

theorem shift_opens {z : ℤ} (nz : z ≠ 0) :
    InvariantOpens (shift z) = Set.range openSub :=
  recover_opens random_fitted randomValuation_faithful random_basis
    (perm_bijective _) (shift_ergodic nz) random_clopen_cover

theorem step_opens :
    InvariantOpens (ExactCompletion.congr step) = Set.range (fromExact ∘ openSub) := by
  ext y
  obtain ⟨x,rfl⟩ := fromExact.surjective y
  rw [step,invariant_opens_iff fromExact (intertwine (shift 1)),shift_opens one_ne_zero]
  exact ⟨fun ⟨u,h⟩ => ⟨u,congrArg fromExact h⟩,fun ⟨u,h⟩ => ⟨u,fromExact.injective h⟩⟩

end Coordinates
end CantorSpace.NullPieces
end
