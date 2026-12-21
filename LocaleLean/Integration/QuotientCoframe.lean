/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.QuotientSupport

/-! # Quotient coframes and least lifts of interval elements

The receiving complete lattice inherits coframe distributivity and
a separating supply of complemented elements. No condition on the
empty or countable covers of its top is imposed.
-/

open Order Order.IsCoframeMap
noncomputable section
namespace Order
variable {L M : Type*} [Coframe L] [CompleteLattice M]
  {F : L → M} (m : IsCoframeMap F) (o : Function.Surjective F) {A B : L}

/-- A local instance, with the given complete lattice unchanged. -/
abbrev IsCoframeMap.quotientCoframe (m : IsCoframeMap F) (o : Function.Surjective F) :
    Coframe M :=
  Coframe.ofMinimalAxioms ⟨by
    intro a S
    have k := congrArg F (sup_iInf_eq (leastLift F a)
      (fun x : S => leastLift F x.val))
    rw [m.map_sup,m.map_iInf,m.map_iInf] at k
    simp only [m.map_sup,m.map_lift o] at k
    rw [sInf_eq_iInf',iInf_subtype']
    exact k.ge⟩

include m o in
theorem IsCoframeMap.quotientBasis (b : ComplementedBasis L) :
    letI := m.quotientCoframe o
    ComplementedBasis M := by
  intro x y h
  rw [← m.map_lift o y,← m.gc_lift]
  apply b
  rintro z ⟨w,c⟩ k
  apply (m.gc_lift _ _).mpr
  apply h (F z) ⟨_,m.isCompl c⟩
  exact (m.gc_lift _ _).mp k

include m in
theorem IntervalComparison.least_lift (k : IntervalComparison A B F) (x : L) :
    leastLift F (F x) = (x ⊓ B) \ A := by
  have d (y : L) : leastLift F (F x) ≤ y ↔ (x ⊓ B) \ A ≤ y := by
    rw [m.gc_lift,k,sdiff_le_iff]
  exact le_antisymm ((d _).mpr le_rfl) ((d _).mp le_rfl)

namespace IntervalWitness
variable (l : A ≤ B) (e : Set.Icc A B ≃o M)

theorem lift (l : A ≤ B) (z : Set.Icc A B) :
    leastLift (quotient l e) (e z) = z.val \ A := by
  have k := (comparison l e).least_lift (coframe l e) z.val
  rw [show quotient l e z.val = e z by
    rw [quotient,Function.comp_apply,intervalProjection_fixed],
    inf_eq_left.mpr z.property.2] at k
  exact k

end IntervalWitness
end Order
end
