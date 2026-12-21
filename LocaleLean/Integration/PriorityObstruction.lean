/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/

import LocaleLean.Integration.EventProjection
import LocaleLean.Integration.PriorityTasks
import LocaleLean.Congruence.Dense

/-! # The sublocale obstructing a priority answer

For a hereditary task P and an event D, intersect the carriers of
the relative complements D ∖ A of all good regions A. A nonzero
obstruction is equivalent to a nonzero subevent on which no answer
works on any nonzero relatively old-open part. The forward direction
takes the largest old open vanishing on the obstruction, the reverse
direction uses Manuell's clear congruence of the vanishing ideal.
-/

namespace LocaleLean.Integration.EventTask
open SigmaCompleteLattice SigmaValuation Conditioning
open SigmaSublocale (IsFitted)
noncomputable section
universe u
variable {X B : Type u} [SigmaFrame X] [SigmaFrame B]
  {b : X →σ B} {D E A F : B} {P Q : LowerSet B} {Z : SigmaSublocale X}

def obstruction (b : X →σ B) (P : LowerSet B) (D : B) : SigmaSublocale X :=
  sInf {Z | ∃ A ∈ P, ∃ F, IsCompl A F ∧ Z = carrier b (D ⊓ F)}

theorem le_obstruction :
    Z ≤ obstruction b P D ↔ ∀ A ∈ P, ∀ F, IsCompl A F → Z ≤ carrier b (D ⊓ F) := by
  refine ⟨fun le A h F c => le.trans (sInf_le ⟨A, h, F, c, rfl⟩), fun h => ?_⟩
  apply le_sInf
  rintro _ ⟨A, p, F, c, rfl⟩
  exact h A p F c

theorem obstruction_le (p : A ∈ P) (c : IsCompl A F) :
    obstruction b P D ≤ carrier b (D ⊓ F) :=
  le_obstruction.mp le_rfl A p F c

theorem obstruction_le_carrier (p : ⊥ ∈ P) : obstruction b P D ≤ carrier b D := by
  simpa only [inf_top_eq] using obstruction_le (b := b) (D := D) p isCompl_bot_top

theorem obstruction_anti (inc : P ≤ Q) : obstruction b Q D ≤ obstruction b P D :=
  le_obstruction.mpr fun _ p _ c => obstruction_le (inc p) c

theorem obstruction_mono (le : D ≤ E) : obstruction b P D ≤ obstruction b P E :=
  le_obstruction.mpr fun _ p _ c =>
    (obstruction_le p c).trans (carrier.mono (inf_le_inf_right _ le))

/-- Old tests invisible on E. -/
def vanishing (b : X →σ B) (E : B) : SigmaIdeal X where
  carrier := {U | b U ⊓ E = ⊥}
  down_closed := fun _ _ le h => bot_unique ((inf_le_inf_right E (b.monotone le)).trans
    (show b _ ⊓ E = ⊥ from h).le)
  bot_mem := by change b ⊥ ⊓ E = ⊥; rw [b.map_bot, bot_inf_eq]
  σSup_mem f h := by
    change b (σSup f) ⊓ E = ⊥
    rw [b.map_σSup, SigmaFrame.σSup_inf_eq, funext
      (show ∀ i, b (f i) ⊓ E = ⊥ from h), σSup_const]

theorem clear_ne_bot (b : X →σ B) (ne : E ≠ ⊥) :
    clearCongr (vanishing b E) ≠ ⊥ := by
  intro e
  have h : (clearCongr (vanishing b E)).rel ⊥ ⊤ := e.symm ▸ (show
    (⊥ : SigmaSublocale X).rel ⊥ ⊤ from trivial)
  have z : b ⊤ ⊓ E = ⊥ := (clearCongr_rel_bot _ _).mp h
  exact ne (by simpa only [b.map_top, top_inf_eq] using z)

/-- A piece with no answer forces its smallest relatively dense
sublocale into every one of the relative complements. -/
theorem clear_le_obstruction (sub : E ≤ D)
    (bad : ∀ V, b V ⊓ E ∈ P → b V ⊓ E = ⊥) :
    clearCongr (vanishing b E) ≤ obstruction b P D := by
  apply le_obstruction.mpr
  intro A good F c
  have test (V : X) : V ∈ vanishing b E ↔ b V ⊓ (D ⊓ F) ⊓ E = ⊥ := by
    change b V ⊓ E = ⊥ ↔ _
    rw [inf_right_comm, inf_comm D F, ← inf_assoc, inf_right_comm (b V ⊓ E) F D,
      inf_assoc (b V) E D, inf_eq_left.mpr sub]
    exact ⟨fun z => by rw [z, bot_inf_eq], fun h => bad V
      (P.lower (c.symm.disjoint_left_iff.mp (disjoint_iff.mpr h)) good)⟩
  apply clearCongr_le_of_meet_iff
  intro U V eq W
  rw [test, test, b.map_inf, b.map_inf, inf_right_comm (b U) (b W),
    carrier.rel_iff.mp eq, inf_right_comm (b V) (b W)]

theorem resolution_of_empty (p : ⊥ ∈ P) (empty : obstruction b P D = ⊥) :
    D ∈ resolution b P := by
  refine ⟨p, fun E sub nz => ?_⟩
  by_contra none
  apply clear_ne_bot b nz
  exact bot_unique ((clear_le_obstruction sub (fun V good =>
    Classical.byContradiction (fun ne => none ⟨V, ne, good⟩))).trans empty.le)

theorem largest_vanishing {ν : SigmaValuation B} (faith : Random.IsFaithful ν)
    (b : X →σ B) (Z : SigmaSublocale X) :
    ∃ U, Z.rel U ⊥ ∧ ∀ V, Z.rel V ⊥ → b V ≤ b U := by
  let T := fun F => ∃ U, b U = F ∧ Z.rel U ⊥
  obtain ⟨_, ⟨U, rfl, z⟩, max⟩ := greatest_of_σSup faith T
    ⟨_, ⊥, rfl, Z.refl _⟩ (by
      intro f h
      choose V e v using h
      exact ⟨σSup V, by rw [b.map_σSup, funext e], by
        simpa only [σSup_const] using Z.σSup_congr (g := fun _ => ⊥) v⟩)
  exact ⟨U, z, fun V h => max _ ⟨V, rfl, h⟩⟩

theorem vanishes_of_le {V W : X} (sub : Z ≤ carrier b D)
    (zero : Z.rel W ⊥) (bound : b V ⊓ D ≤ b W) : Z.rel V ⊥ := by
  apply Z.trans (b := V ⊓ W)
  · apply sub
    rw [carrier.rel_iff, b.map_inf, inf_right_comm, inf_eq_left.mpr bound]
  simpa only [inf_bot_eq] using Z.inf_congr (Z.refl V) zero

theorem empty_of_resolution {ν : SigmaValuation B} (faith : Random.IsFaithful ν)
    (bool : ComplementedLattice B) (res : D ∈ resolution b P) (sub : Z ≤ carrier b D)
    (step : ∀ V W K, Z.rel W ⊥ → IsCompl (b W) K → b V ⊓ (D ⊓ K) ∈ P → Z.rel V ⊥) :
    Z = ⊥ := by
  obtain ⟨W, zero, max⟩ := largest_vanishing faith b Z
  obtain ⟨K, c⟩ := bool.exists_isCompl (b W)
  have empty : D ⊓ K = ⊥ := by
    by_contra ne
    obtain ⟨V, hit, good⟩ := res.2 _ inf_le_left ne
    exact hit (bot_unique ((inf_le_inf (max _ (step V W K zero c good)) inf_le_right).trans
      c.inf_eq_bot.le))
  have top := vanishes_of_le (V := ⊤) sub zero
    (inf_le_right.trans (c.inf_right_eq_bot_iff.mp empty))
  have all (U : X) : Z.rel U ⊥ := by
    simpa only [inf_top_eq, inf_bot_eq] using Z.inf_congr (Z.refl U) top
  exact bot_unique fun U V _ => Z.trans (all U) (Z.symm (all V))

theorem resolution_iff_empty {ν : SigmaValuation B} (faith : Random.IsFaithful ν)
    (bool : ComplementedLattice B) (p : ⊥ ∈ P) :
    D ∈ resolution b P ↔ obstruction b P D = ⊥ := by
  refine ⟨fun h => empty_of_resolution faith bool h (obstruction_le_carrier p) ?_,
    resolution_of_empty p⟩
  intro V W K zero c good
  obtain ⟨F, d⟩ := bool.exists_isCompl (b V ⊓ (D ⊓ K))
  apply vanishes_of_le (obstruction_le good d) zero
  rw [← c.inf_right_eq_bot_iff, inf_comm D F, ← inf_assoc, inf_right_comm (b V) F D,
    inf_right_comm _ F K, inf_assoc (b V) D K, d.inf_eq_bot]

theorem obstruction_closed {U : X} (p : ⊥ ∈ P) (c : IsCompl (b U) E) :
    obstruction b P (D ⊓ E) = SigmaSublocale.closedSub U ⊓ obstruction b P D := by
  apply le_antisymm
  · exact le_inf ((obstruction_le_carrier p).trans
      (carrier.le_closed_iff.mpr (c.symm.disjoint.mono_left inf_le_right)))
      (obstruction_mono inf_le_left)
  apply le_obstruction.mpr
  intro A good F d
  rw [inf_right_comm, carrier.inf_closed b c]
  exact inf_le_inf_left _ (obstruction_le good d)

theorem obstruction_open (p : ⊥ ∈ P) (U : X) :
    obstruction b P (D ⊓ b U) = SigmaSublocale.openSub U ⊓ obstruction b P D := by
  apply le_antisymm
  · exact le_inf ((obstruction_le_carrier p).trans
      (carrier.le_open_iff.mpr inf_le_right)) (obstruction_mono inf_le_left)
  apply le_obstruction.mpr
  intro A good F d
  rw [inf_right_comm, carrier.inf_open]
  exact inf_le_inf_left _ (obstruction_le good d)

/-- On a fitted observer the entire obstruction, including its
null part, is unchanged by closing the task under priority answers. -/
theorem obstruction_resolution {ν : SigmaValuation B} (faith : Random.IsFaithful ν)
    (bool : ComplementedLattice B) (fit : IsFitted X) (p : ⊥ ∈ P) :
    obstruction b (resolution b P) D = obstruction b P D := by
  refine le_antisymm (obstruction_anti (resolution b).le_apply) ?_
  apply le_obstruction.mpr
  intro A h F c
  apply fit
  intro U cov
  obtain ⟨K, d⟩ := bool.exists_isCompl (b U)
  have le : D ⊓ K ≤ A := by
    rw [← c.inf_right_eq_bot_iff, inf_right_comm]
    exact (d.disjoint.mono_left (carrier.le_open_iff.mp cov)).eq_bot
  have empty : obstruction b P (D ⊓ K) = ⊥ :=
    (resolution_iff_empty faith bool p).mp ((resolution b P).lower le h)
  rw [obstruction_closed p d] at empty
  exact (closedSub_isCompl_openSub U).disjoint_left_iff.mp
    (disjoint_iff.mpr empty).symm

theorem resolution_eq_iff {ν : SigmaValuation B} (faith : Random.IsFaithful ν)
    (bool : ComplementedLattice B) (fit : IsFitted X) (p : ⊥ ∈ P) (q : ⊥ ∈ Q) :
    resolution b P = resolution b Q ↔ obstruction b P = obstruction b Q := by
  constructor
  · intro h
    funext T
    rw [← obstruction_resolution faith bool fit p, h, obstruction_resolution faith bool fit q]
  intro e
  apply SetLike.ext
  intro T
  rw [resolution_iff_empty faith bool p, e, resolution_iff_empty faith bool q]

end
end LocaleLean.Integration.EventTask
