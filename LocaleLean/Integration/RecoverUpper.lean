/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.RecoverBeforeQuotient
import LocaleLean.Integration.RegularSurvivor
import LocaleLean.Integration.IntervalLaws

/-! # Recovering the region below a given upper interval

A rare element containing no nonempty regular overlap can be
recovered together with the original lattice. This applies in
particular to every element admitting countable subcovers on
the coin and to every subregion of such an element.
-/

open Order Order.IsCoframeMap LocaleLean.Integration
noncomputable section
namespace Order
variable {L M : Type*} [Coframe L] [CompleteLattice M] {A : L}

/-- No nonempty boundary of a regular region lies in A. -/
def NoBoundary (A : L) := ∀ x, ￢x ⊓ ￢￢x ≤ A → ￢x ⊓ ￢￢x = ⊥

theorem NoBoundary.mono {B : L} (h : NoBoundary B) (l : A ≤ B) : NoBoundary A :=
  fun x k => h x (k.trans l)

namespace IntervalWitness
variable (e : Set.Icc A ⊤ ≃o M)
local notation "q" => (quotient (le_top (a := A)) e)

theorem upper_support (r : IsRare A) : support q = ⊤ := by
  rw [(comparison le_top e).support_eq (coframe le_top e)]
  exact top_unique (r _ (sdiff_le_iff.mp le_rfl))

theorem upper_kill (x : L) : q x = ⊥ ↔ x ≤ A := by
  rw [(comparison le_top e).kill_iff (coframe le_top e),inf_top_eq]

theorem upper_boundaries (n : NoBoundary A) : ReflectsBoundaries q :=
  fun x z => n x ((upper_kill e _).mp z)

variable (r : IsRare A) (n : NoBoundary A) (b : ComplementedBasis L)
  (a : CountableMeetsAt (⊥ : L)) (s : PartitionSound L)

/-- Any complete lattice identified with the given upper interval
determines L via a partition completion. -/
def recoverUpper : L ≃o PartitionCompletion M :=
  (coframe le_top e).reconstruct (onto le_top e) (upper_support e r)
    (upper_boundaries e n) b a s

theorem evaluate_upper (x : L) :
    PartitionCompletion.evaluate (recoverUpper e r n b a s x) = q x :=
  (coframe le_top e).evaluate_reconstruct (onto le_top e) (upper_support e r)
    (upper_boundaries e n) b a s x

theorem recover_bottom (x : L) :
    PartitionCompletion.evaluate (recoverUpper e r n b a s x) = ⊥ ↔ x ≤ A := by
  rw [evaluate_upper,upper_kill]

theorem recover_mark :
    IsGreatest {y : PartitionCompletion M | PartitionCompletion.evaluate y = ⊥}
      (recoverUpper e r n b a s A) := by
  refine ⟨(recover_bottom e r n b a s _).mpr le_rfl,?_⟩
  intro y j
  obtain ⟨x,rfl⟩ := (recoverUpper e r n b a s).surjective y
  exact (recoverUpper e r n b a s).monotone ((recover_bottom e r n b a s x).mp j)

end IntervalWitness
end Order
end
namespace SigmaValuation.RegularAvoidance
open SigmaValuation
variable {X : Type*} [SigmaFrame X] {μ : SigmaValuation X} [μ.IsFiniteValuation]
  (f : Random.IsFaithful μ) (g : ClopenGenerated X)
  (a : ∀ Y : SigmaSublocale X, ¬ IsAtom Y) (b : SigmaFrame.HasCountableBasis X)

include f g a b in
theorem noBoundary {K : SigmaSublocale X} (c : HasCountableSubcover K) : NoBoundary K :=
  fun x => pair f g a b c (hnot_hnot_hnot x) (hnot_hnot_hnot (￢x))

end SigmaValuation.RegularAvoidance
