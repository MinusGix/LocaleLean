/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.PointWedge
import LocaleLean.Integration.WidePush
import LocaleLean.Integration.RationalPerturbation

/-! # A point mass with extensions but no cocontinuous extension

Attach the cube at any distinguished point of another space. Every
cube evaluation away from the attachment still sees countable joins,
so the large cube gives extensions regardless of the original logic.
The original obstruction to charging the attachment survives.
-/

namespace LocaleLean.Integration.WideCube
open SigmaSublocale SigmaCompleteLattice SigmaValuation
open scoped ENNReal
noncomputable section
open SigmaFrame.Wedge SigmaValuation.FiniteLaw

theorem nontrivial_width : ¬ Small (∅ : Set Index)ᶜ := by
  intro h
  obtain ⟨_,bad⟩ := h.missing
  exact bad (Set.notMem_empty _)

/-- All cube events missing the origin can be realized by tests
supported on the cube, with no conditions on the other component. -/
def Away {Y : Type*} [SigmaFrame Y] (f : Y →σ Events) :=
  ∀ a : Events, origin ∉ a.val → ∃ b : Y, f b = a ∧ ∀ u, a ≤ f u → b ≤ u

theorem away_detects {Y : Type*} [SigmaFrame Y] {f : Y →σ Events} (h : Away f)
    (x : Cube) (ne : x ≠ origin) : DetectsJoins (kernel ((point x).comp f)) := by
  apply Point.detects_of_refines
  intro u yes
  obtain ⟨i,t⟩ := Function.ne_iff.mp ne
  let a := negative (zeroAt i) ⊓ negative (σSup fun n => negative (f (u n)))
  have out : origin ∉ a.val := fun e => e.1 rfl
  have ax : x ∈ a.val := by
    refine ⟨t,?_⟩
    change x ∉ ⋃ n, (f (u n)).valᶜ
    exact fun e => (Set.mem_iUnion.mp e).elim fun j m => m (yes j)
  obtain ⟨b,e,l⟩ := h a out
  have y : x ∈ (f b).val := e.symm ▸ ax
  refine ⟨b,⊥,y,fun r => (show ((point x).comp f) ⊥ = False from
    ((point x).comp f).map_bot).mp r,fun n => le_sup_of_le_right (l _ ?_)⟩
  intro z m
  by_contra bad
  exact m.2 (Set.mem_iUnion.mpr ⟨n,bad⟩)

variable {X : Type*} [SigmaFrame X] (p : Point X)

abbrev Attached := SigmaFrame.Wedge (point origin) p
abbrev project := first (point origin) p
abbrev tip := joint (point origin) p

theorem away_project : Away (project p) := by
  intro a n
  exact ⟨⟨(a,⊥),(eq_false n).trans p.map_bot.symm⟩,rfl,fun _ l => ⟨l,bot_le⟩⟩

theorem canonical_iff : (pointLaw (tip p)).BooleanContinuity ↔
    (pointLaw p).BooleanContinuity := by
  rw [joint_iff]
  exact and_iff_right ((point_iff_detects _).mpr fun a => (point_join _ a).mp)

def attachedLaw : SigmaValuation (SigmaSublocale (Attached p)) :=
  push (project p) nontrivial_width (away_detects (away_project p))

instance : (attachedLaw p).IsProbabilityValuation := by unfold attachedLaw; infer_instance

theorem attached_opens : (attachedLaw p).onOpens = dirac (tip p) :=
  push_opens _ _ _

theorem no_charge (h : ¬ (pointLaw p).BooleanContinuity)
    (ρ : SigmaValuation (SigmaSublocale (Attached p))) [ρ.IsFiniteValuation] :
    ρ (kernel (tip p)) = 0 :=
  Classical.byContradiction fun pos => h ((canonical_iff p).mp
    ((point_iff_charged _).mpr ⟨ρ,inferInstance,pos⟩))

/-- Existence of an extension does not imply existence of a
cocontinuous extension, even for the Dirac law at one point. -/
theorem extension_without_canonical :
    let q := tip RationalRays.cut
    (∃ ρ : SigmaValuation (SigmaSublocale (Attached RationalRays.cut)),
      ρ.IsProbabilityValuation ∧ ρ.onOpens = dirac q) ∧
    (∀ ρ : SigmaValuation (SigmaSublocale (Attached RationalRays.cut)),
      ρ.onOpens = dirac q → ¬ ρ.IsCocontinuous) ∧
    ¬ (pointLaw q).BooleanContinuity := by
  have h := mt (canonical_iff RationalRays.cut).mp RationalRays.cut_fails
  refine ⟨⟨attachedLaw _,inferInstance,attached_opens _⟩,fun ρ e c => h ?_,h⟩
  exact (boolean_iff_valuation _).mpr ⟨ρ,(FiniteLaw.cocontinuous_iff (μ := pointLaw _) e).mp c⟩

end
end LocaleLean.Integration.WideCube
