/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.RecoverNegative

/-! # The two permutations force the regular presentation at every weight

Invariance under the controlled flip forces its moved part to be
observable. This supplies the reverse inclusion missing from the
general predecessor test when the competing basis is arbitrary.
-/

open LocaleLean.Integration Order SigmaValuation SigmaCompleteLattice
noncomputable section
namespace SigmaSublocale
variable {X Y : Type*} [SigmaFrame X] [SigmaFrame Y]
local notation "L" => SigmaSublocale X
local notation "B" => Clopen (SigmaSublocale X)

theorem moved_in_presentation [IsRegularσFrame Y] (pr : SigmaFrame.HasPrincipalIdeals Y)
    (e : SigmaSublocale Y ≃o L) {F : L → L} (h : IsCoframeMap F)
    (k : Set.MapsTo F (Set.range (e ∘ openSub)) (Set.range (e ∘ openSub)))
    {D : L} (d : Moved F D) : D ∈ Set.range (e ∘ openSub) := by
  let G := e.symm ∘ F ∘ e
  have r : IsCoframeMap G :=
    ((IsCoframeMap.of_iso e).comp h).comp (IsCoframeMap.of_iso _)
  have t (x) : G (openSub x) ∈ Set.range openSub := by
    obtain ⟨y,a⟩ := k (Set.mem_range_self x)
    exact ⟨y,(e.symm_apply_apply _).symm.trans (congrArg e.symm a)⟩
  obtain ⟨b,j,_⟩ := (pullback_iff_opens r).mpr t
  have m (x) : pullback b (e.symm x) = e.symm (F x) := by
    rw [j,show G (e.symm x) = e.symm (F (e (e.symm x))) from rfl,e.apply_symm_apply]
  obtain ⟨y,a⟩ := moved_open pr ((moved_map_iff e.symm m).mpr d)
  exact ⟨y,(congrArg e a).trans (e.apply_symm_apply _)⟩

end SigmaSublocale
end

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

theorem unique_regular {Y : Type*} [SigmaFrame Y] [IsRegularσFrame Y]
    (e : SigmaSublocale Y ≃o L)
    (s : shift 1 '' Set.range (e ∘ openSub) = Set.range (e ∘ openSub))
    (g : Set.MapsTo gate (Set.range (e ∘ openSub)) (Set.range (e ∘ openSub))) :
    Set.range (e ∘ openSub) = Set.range openSub := by
  have ny := SigmaValuation.along_strict random_fitted randomValuation_faithful e
  have m := moved_in_presentation ny.principalIdeals e (IsCoframeMap.of_iso gate) g gate_moved
  refine Set.Subset.antisymm ?_ (positive_generates (Observable.KernelFamily.of_iso e) s g m)
  exact predecessor_subset random_fitted randomValuation_faithful random_basis
    (shift_ergodic (z := 1) one_ne_zero) e fun _ h => s.ge h

end Coordinates
end CantorSpace.NullPieces
end
