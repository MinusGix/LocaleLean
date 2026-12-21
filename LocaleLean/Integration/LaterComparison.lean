/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.StageImage

/-! # Inequality with a countably presented target is witnessed at a stage

The countability condition is Lindelöfness in the dual frame.
In a fitted presentation this is equivalent to being a Gδ region.
The source of the inequality can be any region.
-/

open SigmaSublocale
open SigmaCompleteLattice
noncomputable section
namespace SigmaFrame
variable {ι : Type*} [Preorder ι] {X : ι → Type*} [∀ i, SigmaFrame (X i)]
  {Y Z : Type*} [SigmaFrame Y] [SigmaFrame Z]
namespace DirectedUnion
variable (U : DirectedUnion X Y) {i j k : ι}

include U in
theorem upper_family {α : Type*} [Countable α] (a : α → ι) (i : ι) :
    ∃ k, i ≤ k ∧ ∀ x, a x ≤ k := by
  obtain ⟨g,r⟩ := ((Set.countable_range a).insert i).exists_eq_range (Set.insert_nonempty _ _)
  obtain ⟨k,h⟩ := U.upper g
  have z : ∀ j ∈ insert i (Set.range a), j ≤ k := by
    rw [r]
    rintro _ ⟨n,rfl⟩
    exact h n
  exact ⟨k,z i (Set.mem_insert _ _),
    fun x => z _ (Set.mem_insert_of_mem _ (Set.mem_range_self x))⟩

theorem step_pull {t : ι} (r : i ≤ t) (h : t ≤ k) (A : SigmaSublocale (X i)) :
    pullback (U.step h) (pullback (U.step r) A) = pullback (U.step (r.trans h)) A := by
  rw [← pullback_comp,U.step_comp]

theorem direct_anti {t : ι} (r : i ≤ t) (s : j ≤ t) (h : t ≤ k)
    (A : SigmaSublocale (X i)) :
    directImage (U.step (s.trans h)) (pullback (U.step (r.trans h)) A) ≤
      directImage (U.step s) (pullback (U.step r) A) := by
  rw [gc_directImage_pullback,← U.step_pull r h,← U.step_pull s h]
  exact pullback_mono _ ((gc_directImage_pullback _).le_u_l _)

/-- If a comparison is true after pullback to the union, a single
later stage witnesses it, provided the right side is Lindelöf in the dual. -/
theorem later_le {A : SigmaSublocale (X i)} {B : SigmaSublocale (X j)}
    (b : Frame.IsLindelofElem (OrderDual.toDual B)) :
    pullback (U.inc i) A ≤ pullback (U.inc j) B ↔
      ∃ k, ∃ r : i ≤ k, ∃ s : j ≤ k, pullback (U.step r) A ≤ pullback (U.step s) B := by
  constructor
  · intro l
    let T := {k // i ≤ k ∧ j ≤ k}
    let F (t : T) := directImage (U.step t.property.2) (pullback (U.step t.property.1) A)
    have q : InfSet.sInf (Set.range F) ≤ B :=
      (U.direct_pull i A j).ge.trans ((gc_directImage_pullback _ _ _).mpr l)
    obtain ⟨S,e,c,g⟩ := b (show Set (SigmaSublocale (X j))ᵒᵈ from Set.range F) q
    let P : Set (SigmaSublocale (X j)) := S
    have ct : Countable P := (show P.Countable from c).to_subtype
    choose t m using fun z : P => (show ∃ t, F t = z.val from e z.property)
    obtain ⟨d,u,v⟩ := U.common i j
    obtain ⟨k,a,w⟩ := U.upper_family (fun z => (t z).val) d
    refine ⟨k,u.trans a,v.trans a,(gc_directImage_pullback _ _ _).mp ?_⟩
    refine le_trans (_root_.le_sInf ?_) (show InfSet.sInf P ≤ B from g)
    intro z o
    let y : P := ⟨z,o⟩
    exact (U.direct_anti (t y).property.1 (t y).property.2 (w y) A).trans_eq (m y)
  rintro ⟨k,r,s,h⟩
  rw [← U.inc_pullback r,← U.inc_pullback s]
  exact pullback_mono _ h

end DirectedUnion
end SigmaFrame
end
