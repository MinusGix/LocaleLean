/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.CountableObstruction

/-! # A necessary test phrased solely in the order of exceptions

Each label must suffer some failure on the distinguished surviving
test. Failures at a given index exclude one another there. In a
realization with principal σ-ideals the labels are countable, even
for an arbitrary coframe map into the target region lattice.
-/

namespace Order
variable {P : Type*} [PartialOrder P]

structure FailureArray (S : Set P) (ι : Type*) where
  anchor : P
  live : anchor ∈ S
  test : ι → ℕ → P
  missing : ∀ i, ∃ a, IsGLB (Set.range (test i)) a ∧ a ∉ S
  separate : ∀ i j, i ≠ j → ∀ n, ∃ a, IsLUB {test i n,test j n} a ∧ DenseBelow S anchor a

end Order

open Order SigmaSublocale SigmaCompleteLattice
noncomputable section
namespace SigmaValuation.ExactChange
variable {X Y : Type*} [SigmaFrame X] [SigmaFrame Y] {ι : Type*}
local notation "L" => SigmaSublocale X

variable {μ : SigmaValuation X} {F : SigmaSublocale X → SigmaSublocale Y}

theorem array_countable (fit : IsFitted X) (pr : SigmaFrame.HasPrincipalIdeals Y)
    (m : IsCoframeMap F) (a : FailureArray (survivors μ F) ι) : Countable ι := by
  apply Failures.countable pr (A := F a.anchor.val.val) a.live
    (fun i n => F (a.test i n).val.val)
  · intro i
    obtain ⟨q,g,k⟩ := a.missing i
    have z : F q.val.val = ⊥ := not_not.mp k
    rw [(exact_glb _ _).mp g,m.map_iInf] at z
    rw [z,inf_bot_eq]
  intro i j h n
  obtain ⟨q,l,k⟩ := a.separate i j h n
  have e := (dense_iff fit m _ _).mp k
  rwa [(exact_lub _ _ _).mp l,m.map_sup] at e

theorem array_faithful {ν : SigmaValuation Y} (fit : IsFitted X) (f : Random.IsFaithful ν)
    (m : IsCoframeMap F) (a : FailureArray (survivors μ F) ι) : Countable ι :=
  array_countable fit f.principalIdeals m a

end SigmaValuation.ExactChange
end
