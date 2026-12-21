/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.ExactSymmetries

/-! # Two named permutations of the exact-exception order

The shift determines the unique invariant probability on the
completion. With the controlled flip it recovers the observable
logic and individually identifies every region. One permutation
cannot give this last rigidity.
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

def step : Exact ≃o Exact := onTests (shift 1)
def turn : Exact ≃o Exact := onTests gate

theorem turn_twice : Function.Involutive turn := fun q =>
  Subtype.ext (Subtype.ext (gate_twice q.val.val))

theorem exact_code (u : ℤ → W) :
    OrbitCode (ExactCompletion.congr step) (ExactCompletion.congr turn) u ↔
      u = fromExact ∘ test :=
  coordinate_recovery fromExact (intertwine (shift 1)) (intertwine gate) u

theorem exact_opens :
    OrbitOpens (ExactCompletion.congr step) (ExactCompletion.congr turn) =
      Set.range (fromExact ∘ openSub) :=
  open_recovery fromExact (intertwine (shift 1)) (intertwine gate)

/-- Only the shift is needed to recover the probability. -/
theorem exact_price (ρ : SigmaValuation W) :
    (ρ ⊤ = 1 ∧ ∀ y, ρ (ExactCompletion.congr step y) = ρ y) ↔
      ∀ x, ρ (fromExact x) = (μ).outerSub x :=
  price_recovery fromExact (intertwine (shift 1)) ρ

theorem exact_price_unique :
    ∃! ρ : SigmaValuation W, ρ ⊤ = 1 ∧ ∀ y, ρ (ExactCompletion.congr step y) = ρ y := by
  refine ⟨((μ).outerSubValuation random_fitted).reindex fromExact.symm,
    (exact_price _).mpr (fun x => ?_),fun ρ h => ?_⟩
  · change (μ).outerSub (fromExact.symm (fromExact x)) = _
    rw [fromExact.symm_apply_apply]
  apply SigmaValuation.ext
  intro y
  obtain ⟨x,rfl⟩ := fromExact.surjective y
  change ρ (fromExact x) = (μ).outerSub (fromExact.symm (fromExact x))
  rw [fromExact.symm_apply_apply,(exact_price ρ).mp h]

theorem exact_rigid (s : Exact ≃o Exact) (a : ∀ q, step (s q) = s (step q))
    (b : ∀ q, turn (s q) = s (turn q)) : s = OrderIso.refl Exact := by
  have e := centralizer (fromTests s) (commutes a) (commutes b)
  rw [← on_from s,e]
  rfl

theorem one_not_rigid (s : Exact ≃o Exact) :
    ∃ f : Exact ≃o Exact, f ≠ OrderIso.refl Exact ∧ ∀ q, s (f q) = f (s q) := by
  by_cases k : s = OrderIso.refl Exact
  · subst s
    obtain ⟨e,_,u,_,_,h⟩ := exists_nonobservable_symmetry
    refine ⟨onTests (extend e),fun a => h u ?_,fun _ => rfl⟩
    have z : extend e = OrderIso.refl L := by
      apply tests_ext
      intro q
      exact congrArg (fun p : Exact => p.val.val) (DFunLike.congr_fun a q)
    rw [z]
    rfl
  exact ⟨s,k,fun _ => rfl⟩

end Coordinates
end CantorSpace.NullPieces
end
