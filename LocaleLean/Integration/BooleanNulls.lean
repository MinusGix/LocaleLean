/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.NullImage
import LocaleLean.Integration.BooleanPresentation

/-! # The trace for a Boolean σ-frame

All bounded-join ideals of null pieces are realized. They reconstruct
the null-generated interval iff the null opens have a greatest member.
No finiteness or countable-basis hypothesis is needed.
-/

namespace SigmaSublocale
variable {X : Type*} [SigmaFrame X]

theorem openSub_eq_closedSub {u v : X} (c : IsCompl u v) :
    openSub u = closedSub v := by
  have cp : IsCompl (openSub u) (openSub v) :=
    IsCompl.of_eq (by rw [← openSub_inf,c.inf_eq_bot,openSub_bot])
      (by rw [← openSub_sup,c.sup_eq_top,openSub_top])
  exact cp.left_unique (closedSub_isCompl_openSub _)

end SigmaSublocale

namespace SigmaValuation
open scoped ENNReal
open SigmaSublocale SigmaCompleteLattice Order BoundedJoinIdeal
variable {X : Type*} [SigmaFrame X] (μ : SigmaValuation X)

/-- A cofinal supply of complemented pieces guarantees surjectivity,
irrespective of whether the trace separates. -/
theorem surjective_of_complemented_bounds
    (h : ∀ A ∈ μ.nullPieces, ∃ K ∈ μ.nullPieces, A ≤ K ∧ IsComplemented K) :
    Function.Surjective (trace μ.nullPieces_lower) := by
  intro I
  apply (realized_iff μ.nullPieces_lower I).mpr
  intro p hp
  obtain ⟨K,z,le,v,c⟩ := h _ p.property
  refine mem_of_bounds μ.nullPieces_lower I p fun b hb => ?_
  exact (inf_eq_left.mpr le).ge.trans (le_on_piece μ.nullPieces_lower c.symm z I hp hb)

theorem test_of_greatest_piece {K : SigmaSublocale X}
    (z : K ∈ μ.nullPieces) (g : ∀ A ∈ μ.nullPieces, A ≤ K) : μ.CompletionTest := by
  have f := intervalIsoOfLocal μ.nullPieces_lower (by
    intro I a b le h
    have z' := μ.nullPieces_lower (show I.realize ≤ K from _root_.sSup_le
      (by rintro _ ⟨p,_,rfl⟩; exact g _ p.property)) z
    let p : μ.nullPieces := ⟨a, μ.nullPieces_lower le z'⟩
    exact h p (mem_of_realize_mem μ.nullPieces_lower I z' p le) le_rfl)
  exact μ.test_of_iso ((comapOrderIso _).trans f)

variable (boolean : ComplementedLattice X)
include boolean

/-- A null sublocale of a Boolean σ-frame lies in a single null open.
Use the closed representatives for countably many cheap envelopes. -/
theorem boolean_null_bound : μ.nullPieces ⊆ μ.inNullOpen := by
  intro A z
  have pick (i : ℕ) : ∃ U, A ≤ openSub U ∧ μ U ≤ (i : ℝ≥0∞)⁻¹ := by
    have lt : μ.outerSub A < (i : ℝ≥0∞)⁻¹ := by
      rw [show μ.outerSub A = 0 from z]
      exact ENNReal.inv_pos.mpr (by simp)
    obtain ⟨U,h⟩ := iInf_lt_iff.mp lt
    obtain ⟨le,k⟩ := iInf_lt_iff.mp h
    exact ⟨U,le,k.le⟩
  choose u sub small using pick
  choose v c using fun n => boolean.exists_isCompl (u n)
  obtain ⟨w,hw⟩ := boolean.exists_isCompl (σSup v)
  have eq := openSub_eq_closedSub hw.symm
  refine ⟨w,?_,le_trans ?_ eq.ge⟩
  · apply le_zero_iff.mp
    apply ge_of_tendsto' ENNReal.tendsto_inv_nat_nhds_zero
    intro i
    refine (μ.mono (openSub_le_openSub_iff.mp ?_)).trans (small i)
    rw [eq,openSub_eq_closedSub (c i)]
    exact closedSub_σSup_le _ _
  apply le_closedSub_σSup
  intro n
  rw [← openSub_eq_closedSub (c n)]
  exact sub n

theorem boolean_surjective : Function.Surjective (trace μ.nullPieces_lower) := by
  apply μ.surjective_of_complemented_bounds
  intro A z
  obtain ⟨u,h,le⟩ := μ.boolean_null_bound boolean z
  exact ⟨_, (μ.outerSub_openSub u).trans h,le,_,openSub_isCompl_closedSub _⟩

theorem boolean_test_iff : μ.CompletionTest ↔ μ.HasGreatestNullOpen := by
  constructor
  · apply μ.greatestNullOpen_of_countableMeets
    intro A z
    obtain ⟨u,h,le⟩ := μ.boolean_null_bound boolean z
    exact ⟨u,h,fun _ sub _ => sub.trans le⟩
  rintro ⟨u,h,ub⟩
  apply μ.test_of_greatest_piece (K := openSub u) ((μ.outerSub_openSub u).trans h)
  intro A z
  obtain ⟨v,k,le⟩ := μ.boolean_null_bound boolean z
  exact le.trans (openSub_mono (ub v k))

end SigmaValuation
