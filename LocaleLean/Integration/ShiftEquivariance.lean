/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.InvariantPresentations
import LocaleLean.Integration.ShiftRecognition

/-! # Equivariance under powers of the coin shift

All intertwining coframe maps are pullbacks of measured maps of
the observable logic. The two powers may be different.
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

variable {s t : ℤ} {F : L → L}

theorem intertwining_price (nt : t ≠ 0) (h : IsCoframeMap F)
    (k : ∀ D, shift s (F D) = F (shift t D)) (D : L) :
    (μ).outerSub (F D) = (μ).outerSub D := by
  have l : h.law (μ) random_fitted = μ := by
    apply shift_law inferInstance nt
    intro u
    rw [h.law_apply,← regions_open,h.law_apply,← show shift s (F (openSub u)) =
      F (regions (translate t) (openSub u)) from k _]
    exact (regions_fair _).price _
  rw [h.outer (μ) random_fitted random_fitted,l]

theorem intertwining_motion (ns : s ≠ 0) (nt : t ≠ 0) (h : IsCoframeMap F)
    (k : ∀ D, shift s (F D) = F (shift t D)) : FairMotion F := by
  let := ClopenGenerated.regular random_clopen_cover
  obtain ⟨f,q,_⟩ := equivariant_pullback random_fitted randomValuation_faithful random_basis
    (shift_ergodic ns) (perm_bijective (translate t)).surjective h k
  refine ⟨f,fun u => ?_,q⟩
  rw [← (μ).outerSub_openSub,← pullback_openSub,q,intertwining_price nt h k,
    (μ).outerSub_openSub]

theorem intertwining_iso (ns : s ≠ 0) (e : L ≃o L)
    (k : ∀ D, shift s (e D) = e (shift t D)) :
    Set.range (e ∘ openSub) = Set.range openSub :=
  conjugate_opens random_fitted randomValuation_faithful random_basis random_clopen_cover
    random_fitted randomValuation_faithful random_basis random_clopen_cover (shift_ergodic ns)
    (perm_bijective _) (perm_bijective (translate t)) e k

theorem commuting_motion {f : Exact ≃o Exact} (k : ∀ q, step (f q) = f (step q)) :
    FairMotion (fromTests f) :=
  intertwining_motion (s := 1) (t := 1) one_ne_zero one_ne_zero
    (IsCoframeMap.of_iso _) (commutes (f := shift 1) k)

theorem unique_family (ns : s ≠ 0) {Y : Type*} [SigmaFrame Y] [IsRegularσFrame Y]
    (b : SigmaFrame.HasCountableBasis Y) (e : SigmaSublocale Y ≃o L)
    (k : shift s '' Set.range (e ∘ openSub) = Set.range (e ∘ openSub)) :
    Set.range (e ∘ openSub) = Set.range openSub := by
  let := ClopenGenerated.regular random_clopen_cover
  exact invariant_presentation random_fitted randomValuation_faithful random_basis
    (shift_ergodic ns) e (perm_bijective _) b k

end Coordinates
end CantorSpace.NullPieces
end
