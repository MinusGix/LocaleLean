/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/

import LocaleLean.Integration.PriorityObstruction
import LocaleLean.Integration.Adherence

/-! # The interval of tasks with a prescribed obstruction

For a sublocale Z inside Ran there are two extremal tasks. The lower
one accepts events whose carriers miss Z. The upper one accepts events
whose complementary carriers contain Z. Both are closed under priority
answers. They need not coincide.
-/

namespace LocaleLean.Integration.EventTask
open SigmaCompleteLattice SigmaValuation Conditioning
open SigmaSublocale (IsFitted openSub closedSub)
noncomputable section
universe u

variable {X B : Type u} [SigmaFrame X] [SigmaFrame B] {b : X →σ B}
  {Z Y : SigmaSublocale X} {P : LowerSet B} {D E : B}

def avoids (b : X →σ B) (Z : SigmaSublocale X) : LowerSet B where
  carrier := {D | Disjoint (carrier b D) Z}
  lower' := fun _ _ le d => d.mono_left (carrier.mono le)

def outside (b : X →σ B) (Z : SigmaSublocale X) : LowerSet B where
  carrier := {D | ∃ F, Disjoint D F ∧ Z ≤ carrier b F}
  lower' := by
    rintro D E le ⟨G, g, sub⟩
    exact ⟨_, g.mono_left le, sub⟩

theorem mem_outside (c : IsCompl D E) : D ∈ outside b Z ↔ Z ≤ carrier b E := by
  refine ⟨?_, fun le => ⟨_, c.disjoint, le⟩⟩
  rintro ⟨F, d, le⟩
  exact le.trans (carrier.mono (c.disjoint_left_iff.mp d.symm))

theorem zero_avoids : ⊥ ∈ avoids b Z :=
  show Disjoint (carrier b ⊥) Z from by rw [carrier.bot]; exact disjoint_bot_left

theorem avoids_le_outside (bool : ComplementedLattice B) (le : Z ≤ carrier b ⊤) :
    avoids b Z ≤ outside b Z := by
  intro D h
  obtain ⟨E, c⟩ := bool.exists_isCompl D
  apply (mem_outside c).mpr
  rw [← c.sup_eq_top, carrier.sup, sup_comm] at le
  exact Disjoint.left_le_of_le_sup_right le (Disjoint.symm h)

theorem outside_iff (bool : ComplementedLattice B) :
    P ≤ outside b Z ↔ Z ≤ obstruction b P ⊤ := by
  rw [le_obstruction]
  simp only [top_inf_eq]
  refine ⟨fun h _ p _ c => (mem_outside c).mp (h p), fun h D d => ?_⟩
  obtain ⟨E, c⟩ := bool.exists_isCompl D
  exact (mem_outside c).mpr (h _ d _ c)

theorem avoids_fixed {ν : SigmaValuation B} (faith : Random.IsFaithful ν)
    (bool : ComplementedLattice B) :
    resolution b (avoids b Z) = avoids b Z := by
  apply le_antisymm _ (resolution b).le_apply
  intro D h
  apply disjoint_iff.mpr
  apply empty_of_resolution faith bool h inf_le_left
  intro V W K zero c good
  have sub : carrier b D ⊓ Z ≤ SigmaSublocale.closedSub W :=
    (SigmaSublocale.le_closedSub_iff_rel_bot _ _).mpr zero
  have le : openSub V ⊓ (carrier b D ⊓ Z) ≤ carrier b (b V ⊓ (D ⊓ K)) := by
    rw [inf_comm (b V), carrier.inf_open, carrier.inf_closed b c]
    exact inf_le_inf_left _ (le_inf sub inf_le_left)
  have eq : openSub V ⊓ (carrier b D ⊓ Z) ≤ ⊥ :=
    (le_inf le (inf_le_right.trans inf_le_right)).trans (Disjoint.le_bot good)
  have e := eq ⊤ ⊥ trivial
  rw [SigmaSublocale.openSub_inf_rel, top_inf_eq, bot_inf_eq] at e
  exact e

theorem avoids_le_of_obstruction_le {ν : SigmaValuation B} (faith : Random.IsFaithful ν)
    (bool : ComplementedLattice B) (p : ⊥ ∈ P) (le : obstruction b P ⊤ ≤ Z) :
    avoids b Z ≤ resolution b P := by
  intro D d
  apply (resolution_iff_empty faith bool p).mpr
  exact bot_unique ((le_inf (obstruction_le_carrier p)
    ((obstruction_mono le_top).trans le)).trans (Disjoint.le_bot d))

theorem outside_fixed {ν : SigmaValuation B} (faith : Random.IsFaithful ν)
    (bool : ComplementedLattice B) (fit : IsFitted X) (le : Z ≤ carrier b ⊤) :
    resolution b (outside b Z) = outside b Z := by
  apply le_antisymm _ (resolution b).le_apply
  have p : ⊥ ∈ outside b Z := (mem_outside isCompl_bot_top).mpr le
  rw [outside_iff bool, obstruction_resolution faith bool fit p, ← outside_iff bool]

theorem obstruction_avoids (fit : IsFitted X) (bool : ComplementedLattice B)
    (le : Z ≤ carrier b ⊤) : obstruction b (avoids b Z) ⊤ = Z := by
  refine le_antisymm ?_ ((outside_iff bool).mp (avoids_le_outside bool le))
  apply fit
  intro U cov
  obtain ⟨D, c⟩ := bool.exists_isCompl (b U)
  have good : D ∈ avoids b Z := (closedSub_isCompl_openSub U).disjoint.mono
    (carrier.le_closed_iff.mpr c.symm.disjoint) cov
  exact (obstruction_le good c.symm).trans (carrier.le_open_iff.mpr inf_le_right)

theorem obstruction_outside (fit : IsFitted X) (bool : ComplementedLattice B)
    (le : Z ≤ carrier b ⊤) : obstruction b (outside b Z) ⊤ = Z :=
  le_antisymm ((obstruction_anti (avoids_le_outside bool le)).trans
    (obstruction_avoids fit bool le).le) ((outside_iff bool).mp le_rfl)

theorem avoids_iff {ν : SigmaValuation B} (faith : Random.IsFaithful ν)
    (bool : ComplementedLattice B) (fit : IsFitted X) (p : ⊥ ∈ P)
    (sub : Z ≤ carrier b ⊤) :
    avoids b Z ≤ resolution b P ↔ obstruction b P ⊤ ≤ Z := by
  refine ⟨fun le => ?_, avoids_le_of_obstruction_le faith bool p⟩
  rw [← obstruction_resolution faith bool fit p]
  exact (obstruction_anti le).trans (obstruction_avoids fit bool sub).le

/-- The two adjoints give the entire fibre over Z. -/
theorem obstruction_interval {ν : SigmaValuation B} (faith : Random.IsFaithful ν)
    (bool : ComplementedLattice B) (fit : IsFitted X) (p : ⊥ ∈ P)
    (sub : Z ≤ carrier b ⊤) :
    obstruction b P ⊤ = Z ↔ avoids b Z ≤ resolution b P ∧ resolution b P ≤ outside b Z := by
  rw [avoids_iff faith bool fit p sub, outside_iff bool,
    obstruction_resolution faith bool fit p, le_antisymm_iff]

end
end LocaleLean.Integration.EventTask
