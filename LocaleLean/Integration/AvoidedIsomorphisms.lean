/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.AvoidedCuts
import LocaleLean.Integration.NoTestMarkings
import LocaleLean.Integration.AboveSymmetries

/-! # The exterior complemented regions as a complete invariant

When neither base contains a nonempty exact part, isomorphisms of
the exterior complemented orders correspond canonically to those of
the upper intervals. Only the cut orders are needed.
-/

open Order Order.IntervalWitness SigmaSublocale LocaleLean.Integration
noncomputable section
namespace SigmaValuation.FiniteLaw
variable {X Y : Type*} [SigmaFrame X] [SigmaFrame Y] {μ : FiniteLaw X} {ν : FiniteLaw Y}
  {A : SigmaSublocale X} {B : SigmaSublocale Y}
  (g : ClopenGenerated X) (b : SigmaFrame.HasCountableBasis X)
  (f : Random.IsFaithful μ.val) (h : NoGDeltaPart A)
  (d : ClopenGenerated Y) (p : SigmaFrame.HasCountableBasis Y)
  (t : Random.IsFaithful ν.val) (u : NoGDeltaPart B)
local notation "I" => Set.Icc A ⊤
local notation "J" => Set.Icc B ⊤

theorem no_test_iff (i : IsFitted X) : NoTest A ↔ NoGDeltaPart A := by
  simp only [NoTest,NoGDeltaPart,tests_top i]

section
variable {M N : Type*} [Coframe M] [Coframe N]
  (e : Set.Icc A ⊤ ≃o M) (k : Set.Icc B ⊤ ≃o N)

def exteriorEquiv : (M ≃o N) ≃ (↥(avoided A) ≃o ↥(avoided B)) :=
  let v := (decision_basis e (basis_regions X) isLindelof_sigmaSublocale_dual).mono
    (Set.subset_univ _)
  let w := (decision_basis k (basis_regions Y) isLindelof_sigmaSublocale_dual).mono
    (Set.subset_univ _)
  (localEquiv v w (sound e (basis_regions X) (hitTests_regions b))
    (sound k (basis_regions Y) (hitTests_regions p))).trans
    (UpperRecovery.changeOrder (avoidedIso g b f h e) (avoidedIso d p t u k))

theorem exterior_apply (z : M ≃o N) (c : avoided A) :
    k (intervalProjection le_top (exteriorEquiv g b f h d p t u e k z c).val.elt) =
      z (e (intervalProjection le_top c.val.elt)) := by
  have w := (avoidedIso d p t u k).apply_symm_apply
    (smallCutsIso z (avoidedIso g b f h e c))
  exact congrArg (fun a : smallCuts N => a.val.elt) w

end

def outsideEquiv : (I ≃o J) ≃ (↥(avoided A) ≃o ↥(avoided B)) :=
  let x := OrderIso.refl I
  let y := OrderIso.refl J
  letI : Fact (A ≤ ⊤) := ⟨le_top⟩
  letI : Fact (B ≤ ⊤) := ⟨le_top⟩
  letI := (coframe le_top x).quotientCoframe (onto le_top x)
  letI := (coframe le_top y).quotientCoframe (onto le_top y)
  exteriorEquiv g b f h d p t u x y

theorem outside_apply (z : I ≃o J) (c : avoided A) :
    intervalProjection (le_top (a := B))
      (outsideEquiv g b f h d p t u z c).val.elt =
      z (intervalProjection le_top c.val.elt) := by
  let x := OrderIso.refl I
  let y := OrderIso.refl J
  let : Fact (A ≤ ⊤) := ⟨le_top⟩
  let : Fact (B ≤ ⊤) := ⟨le_top⟩
  let := (coframe le_top x).quotientCoframe (onto le_top x)
  let := (coframe le_top y).quotientCoframe (onto le_top y)
  exact exterior_apply g b f h d p t u x y z c

end SigmaValuation.FiniteLaw
end
