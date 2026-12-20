/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.ClosedPoints
import LocaleLean.Integration.PointJoins
import LocaleLean.Integration.CountableExtension

/-! # Extension tests using only the order of zero pieces

For an extreme law, boundedness of every sequence of Boolean zeros
decides existence of a cocontinuous extension. A greatest zero piece
is equivalent to complementation of the point.
-/

open SigmaValuation SigmaCompleteLattice Order BoundedJoinIdeal NullMixtures
noncomputable section

namespace Order

def BoundsSequences (P : Type*) [LE P] : Prop := ∀ f : ℕ → P, ∃ p, ∀ n, f n ≤ p

theorem BoundsSequences.map {P Q : Type*} [Preorder P] [Preorder Q]
    (h : BoundsSequences P) (e : P ≃o Q) : BoundsSequences Q := by
  intro f
  obtain ⟨p,k⟩ := h (e.symm ∘ f)
  exact ⟨e p,fun n => e.symm_apply_le.mp (k n)⟩

theorem bounds_avoids {L : Type*} [Coframe L] {r : L} (a : IsAtom r) :
    BoundsSequences (avoids r) ↔ DetectsJoins r := by
  refine ⟨fun h f k => ?_,fun d f => ?_⟩
  · by_contra! m
    obtain ⟨p,l⟩ := h (fun n => ⟨f n,(avoids_iff a).mpr (m n)⟩)
    exact (avoids_iff a).mp p.property (k.trans (σSup_le f p.val l))
  refine ⟨⟨σSup (fun n => (f n).val),(avoids_iff a).mpr ?_⟩,fun n =>
    le_σSup (fun i => (f i).val) n⟩
  intro l
  obtain ⟨i,t⟩ := d _ l
  exact (avoids_iff a).mp (f i).property t

end Order

namespace ProbabilityLaw
open FiniteLaw
variable {X : Type*} [SigmaFrame X] {p : ProbabilityLaw X}

theorem bounded_iff (h : Extreme mix p) :
    BoundsSequences p.booleanZeros ↔ p.finite.BooleanContinuity := by
  obtain ⟨x,rfl⟩ := extreme_iff_point.mp h
  rw [point_zeros,bounds_avoids x.kernel_atom]
  exact (point_iff_detects x).symm

theorem greatest_iff (h : Extreme mix p) :
    (∃ a : p.booleanZeros, ∀ b : p.booleanZeros, b ≤ a) ↔ IsComplemented p.finite.carrier := by
  rw [(extreme_zeros h).1,complemented_iff_greatest (basis_regions X)]

theorem unique_iff_bounded (cc : ComplementedCCC (SigmaSublocale X)) (h : Extreme mix p) :
    (∃! ρ : SigmaValuation (SigmaSublocale X), ρ.onOpens = p.val) ↔
      BoundsSequences p.booleanZeros :=
  (unique_iff_rare (μ := p.finite) cc).trans
    ((boolean_iff_rare cc p.finite).symm.trans (bounded_iff h).symm)

end ProbabilityLaw

namespace Point
variable {X : Type*} [SigmaFrame X] {x : Point X}

theorem ordinary_bound (x : Point X) : BoundsSequences (dirac x).nullPieces := by
  intro f
  let g := fun n => (f n).val
  refine ⟨⟨⨆ n, g n,?_⟩,fun n => le_iSup g n⟩
  exact (dirac x).nullPieces_closed (Set.range g) (by rintro _ ⟨i,rfl⟩; exact (f i).property)
    (Set.countable_range _)

theorem extension_of_closed (c : closureRegion x = SigmaSublocale.kernel x) :
    (FiniteLaw.pointLaw x).BooleanContinuity := by
  apply (ProbabilityLaw.bounded_iff (ProbabilityLaw.dirac_extreme x)).mp
  rw [← (same_zeros x).mpr c]
  exact ordinary_bound x

end Point
end
