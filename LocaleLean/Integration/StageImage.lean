/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.UnionRegions
import LocaleLean.SigmaSublocale.CoframeMaps

/-! # When an equation becomes true on a pulled-back region

Every equation in the full pullback is already true at some stage.
Its direct image back to an earlier stage can be smaller than the
original region. The exact formula uses *all* later stages.
-/

open SigmaSublocale
open SigmaCompleteLattice
noncomputable section
namespace SigmaFrame
variable {ι : Type*} [Preorder ι] {X : ι → Type*} [∀ i, SigmaFrame (X i)]
  {Y Z : Type*} [SigmaFrame Y] [SigmaFrame Z]
namespace DirectedUnion
variable (U : DirectedUnion X Y) {i j k : ι}

open Classical in
def atLater (i : ι) (A : SigmaSublocale (X i)) (j : ι) : SigmaSublocale (X j) :=
  if h : i ≤ j then pullback (U.step h) A else ⊤

theorem atLater_eq (h : i ≤ j) (A : SigmaSublocale (X i)) :
    U.atLater i A j = pullback (U.step h) A := dite_eq_left h

theorem persistent_atLater (i : ι) (A : SigmaSublocale (X i)) :
    U.Persistent (U.atLater i A) := by
  intro j k h
  by_cases t : i ≤ j
  · rw [U.atLater_eq t,U.atLater_eq (t.trans h),← pullback_comp,U.step_comp]
  rw [show U.atLater i A j = ⊤ from dite_eq_right t,pullback_top]
  exact le_top

theorem inc_pullback (h : i ≤ j) (A : SigmaSublocale (X i)) :
    pullback (U.inc j) (pullback (U.step h) A) = pullback (U.inc i) A := by
  rw [← pullback_comp,U.inc_comp]

theorem pullback_eq (i : ι) (A : SigmaSublocale (X i)) :
    pullback (U.inc i) A = (U.persistent_atLater i A).region := by
  apply le_antisymm
  · apply ((U.persistent_atLater i A).le_iff _).mpr
    intro j
    by_cases t : i ≤ j
    · rw [U.atLater_eq t,U.inc_pullback]
    rw [show U.atLater i A j = ⊤ from dite_eq_right t,pullback_top]
    exact le_top
  apply le_pullback_of_forall
  intro x y k
  refine ⟨i,x,y,rfl,rfl,?_⟩
  rw [U.atLater_eq le_rfl,U.step_refl]
  exact pullback_of_rel SigmaFrameHom.id k

theorem later_rel (i : ι) (A : SigmaSublocale (X i)) (j : ι) (x y : X j) :
    (pullback (U.inc i) A).rel (U.inc j x) (U.inc j y) ↔
      ∃ k, ∃ h : i ≤ k, ∃ l : j ≤ k,
        (pullback (U.step h) A).rel (U.step l x) (U.step l y) := by
  rw [U.pullback_eq]
  change U.Related (U.atLater i A) (U.inc j x) (U.inc j y) ↔ _
  rw [(U.persistent_atLater i A).at_stage]
  constructor
  · rintro ⟨t,e,r⟩
    obtain ⟨k,h,l⟩ := U.common i t
    have z := (U.persistent_atLater i A).later r l
    rw [U.atLater_eq h,← SigmaFrameHom.comp_apply,← SigmaFrameHom.comp_apply,U.step_comp] at z
    exact ⟨k,h,e.trans l,z⟩
  rintro ⟨k,h,l,r⟩
  exact ⟨k,l,by rw [U.atLater_eq h]; exact r⟩

/-- Recover the image of a pullback even when no individual step
has a surjective direct image. -/
theorem direct_pull (i : ι) (A : SigmaSublocale (X i)) (j : ι) :
    directImage (U.inc j) (pullback (U.inc i) A) =
      ⨅ t : {k // i ≤ k ∧ j ≤ k},
        directImage (U.step t.property.2) (pullback (U.step t.property.1) A) := by
  apply le_antisymm
  · refine _root_.le_iInf fun t => ?_
    have p := U.image_step t.property.2 (pullback (U.inc i) A)
    rw [← p]
    apply (gc_directImage_pullback _).monotone_l
    exact (gc_directImage_pullback _ _ _).mpr (U.inc_pullback t.property.1 A).ge
  intro x y r
  obtain ⟨k,h,l,e⟩ := (U.later_rel i A j x y).mp r
  let t : {k // i ≤ k ∧ j ≤ k} := ⟨k,h,l⟩
  exact _root_.iInf_le (fun u : {k // i ≤ k ∧ j ≤ k} =>
    directImage (U.step u.property.2) (pullback (U.step u.property.1) A)) t x y e

end DirectedUnion
end SigmaFrame
end
