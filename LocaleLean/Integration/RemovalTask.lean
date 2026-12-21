/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/

import LocaleLean.Integration.NullObstructions
import LocaleLean.Integration.ObserverMaps
import LocaleLean.Integration.TaskObservers

/-! # Removal of a sublocale as a certification task

The answers are old open neighbourhoods of Z. An answer is good where
that neighbourhood is ruled out. After an acquisition, the obstruction
is exactly the inverse image of Z inside the relevant carrier.
-/

namespace LocaleLean.Integration.EventTask
open SigmaCompleteLattice SigmaValuation Conditioning TailLaw
open SigmaSublocale (IsFitted openSub pullback)
noncomputable section
universe u
variable {X Y B : Type u} [SigmaFrame X] [SigmaFrame Y] [SigmaFrame B]
  {j : X →σ B} {p : Y →σ B} {b : X →σ Y} {D A : B} {Z : SigmaSublocale X}

def refute (j : X →σ B) (Z : SigmaSublocale X) : LowerSet B where
  carrier := {A | ∃ U, Z ≤ openSub U ∧ Disjoint A (j U)}
  lower' := by
    rintro D E le ⟨U, z, d⟩
    exact ⟨_, z, d.mono_left le⟩

theorem zero_refute : ⊥ ∈ refute j Z :=
  ⟨⊤, by rw [SigmaSublocale.openSub_top]; exact le_top, disjoint_bot_left⟩

theorem refute_le_avoids : refute j Z ≤ avoids j Z := by
  rintro D ⟨U, z, d⟩
  exact (closedSub_isCompl_openSub U).disjoint.mono (carrier.le_closed_iff.mpr d) z

theorem refute_join {E : B} (h : D ∈ refute j Z) (k : E ∈ refute j Z) :
    D ⊔ E ∈ refute j Z := by
  obtain ⟨U, u, du⟩ := h
  obtain ⟨V, v, dv⟩ := k
  refine ⟨U ⊓ V, by rw [SigmaSublocale.openSub_inf]; exact le_inf u v, ?_⟩
  rw [j.map_inf, disjoint_sup_left]
  exact ⟨du.mono_right inf_le_left, dv.mono_right inf_le_right⟩

theorem refute_obstruction (fit : IsFitted X) (bool : ComplementedLattice B)
    (over : ∀ U, p (b U) = j U) :
    obstruction p (refute j Z) D = carrier p D ⊓ pullback b Z := by
  refine le_antisymm (le_inf (obstruction_le_carrier zero_refute) ?_) ?_
  · rw [SigmaSublocale.pullback_eq_sInf_openSub_of_fitted fit]
    apply le_sInf
    rintro _ ⟨U, z, rfl⟩
    obtain ⟨E, c⟩ := bool.exists_isCompl (j U)
    have ok : E ∈ refute j Z := ⟨U, z, c.symm.disjoint⟩
    exact (obstruction_le ok c.symm).trans (carrier.le_open_iff.mpr
      (inf_le_right.trans (over U).ge))
  apply le_obstruction.mpr
  rintro A ⟨U, z, d⟩ F c
  have le : pullback b Z ≤ openSub (b U) := by
    rw [← SigmaSublocale.pullback_openSub]
    exact SigmaSublocale.pullback_mono _ z
  refine (inf_le_inf_left (carrier p D) le).trans ?_
  rw [inf_comm, ← carrier.inf_open, over]
  exact carrier.mono (inf_le_inf_left _ (c.disjoint_left_iff.mp d.symm))

theorem refute_resolution {ν : SigmaValuation B} (faith : Random.IsFaithful ν)
    (bool : ComplementedLattice B) (fit : IsFitted X) :
    resolution j (refute j Z) = avoids j Z := by
  apply SetLike.ext
  intro D
  rw [resolution_iff_empty faith bool zero_refute,
    refute_obstruction (b := SigmaFrameHom.id) fit bool (fun _ => rfl),
    SigmaSublocale.pullback_id, ← disjoint_iff]
  rfl

theorem carrier_top_of_injective (inj : Function.Injective p) :
    carrier p ⊤ = ⊤ := by
  apply top_unique
  intro U V h
  rw [carrier.rel_iff, inf_top_eq, inf_top_eq] at h
  exact inj h

theorem refute_iff_removed {ν : SigmaValuation B} (faith : Random.IsFaithful ν)
    (bool : ComplementedLattice B) (fit : IsFitted X)
    (over : ∀ U, p (b U) = j U) (inj : Function.Injective p) :
    ⊤ ∈ resolution p (refute j Z) ↔ pullback b Z = ⊥ := by
  rw [resolution_iff_empty faith bool zero_refute, refute_obstruction fit bool over,
    carrier_top_of_injective inj, top_inf_eq]

/-- The same removal predicate, phrased directly for a family of
reports inside the fixed event algebra. -/
def Removes (j : X →σ B) (Z : SigmaSublocale X) (S : Set B) : Prop :=
  ∀ E : B, E ≠ ⊥ → ∃ F ∈ S, F ⊓ E ≠ ⊥ ∧ F ⊓ E ∈ refute j Z

variable {S T : Set B} {ν : SigmaValuation B}

theorem Removes.mono (h : Removes j Z S) (le : S ⊆ T) : Removes j Z T := by
  intro E ne
  obtain ⟨F, f, nz, ok⟩ := h E ne
  exact ⟨F, le f, nz, ok⟩

theorem removes_range :
    Removes j Z (Set.range p) ↔ ⊤ ∈ resolution p (refute j Z) := by
  constructor
  · intro h
    refine ⟨zero_refute, fun E _ ne => ?_⟩
    obtain ⟨_, ⟨U, rfl⟩, ok⟩ := h E ne
    exact ⟨U, ok⟩
  intro h E ne
  obtain ⟨U, ok⟩ := h.2 E le_top ne
  exact ⟨_, Set.mem_range_self U, ok⟩

theorem Removes.charts_le (faith : Random.IsFaithful ν) (bool : ComplementedLattice B)
    (fit : IsFitted X) (h : Removes j Z S) :
    charts j S ⊆ avoids j Z := by
  intro D d
  rw [← refute_resolution faith bool fit]
  refine ⟨zero_refute, fun E le ne => ?_⟩
  obtain ⟨F, f, hit, ok⟩ := h E ne
  obtain ⟨U, eq⟩ := d F f
  refine ⟨U, ?_⟩
  rw [← inf_eq_right.mpr le, ← inf_assoc, ← eq, inf_assoc, inf_eq_right.mpr le]
  exact ⟨hit, ok⟩

theorem removes_of_solves (faith : Random.IsFaithful ν) (bool : ComplementedLattice B)
    (fit : IsFitted X) (s : ReportFamily j S) (h : Solves (avoids j Z) S) :
    Removes j Z S := by
  obtain ⟨W, cov, ok⟩ := h
  intro E ne
  obtain ⟨i, hit⟩ : ∃ i, W i ⊓ E ≠ ⊥ := by
    by_contra! none
    apply ne
    rw [← top_inf_eq E, ← cov, SigmaFrame.σSup_inf_eq, funext none, σSup_const]
  have good : W i ∈ resolution j (refute j Z) :=
    (refute_resolution faith bool fit).symm ▸ (ok i).2
  obtain ⟨U, live, a⟩ := good.2 _ inf_le_left hit
  exact ⟨_, s.inf (s.old U) (ok i).1, by rw [inf_assoc]; exact ⟨live, a⟩⟩

theorem removes_on_charts (faith : Random.IsFaithful ν) (bool : ComplementedLattice B)
    (fit : IsFitted X) (s : ReportFamily j S) (ch : Solves (charts j S) S) :
    Removes j Z S ↔ Solves (avoids j Z) S := by
  refine ⟨fun h => ?_, removes_of_solves faith bool fit s⟩
  obtain ⟨W, full, ok⟩ := ch
  exact ⟨W, full, fun i => ⟨(ok i).1, h.charts_le faith bool fit (ok i).2⟩⟩

variable {μ : SigmaValuation X} [IsFiniteValuation μ] {fit : IsFitted X}
local notation "H" => Hull μ fit
local notation "J" => embed μ fit

theorem placement_removes {ρ : SigmaValuation Y} (R : HullPlacement μ fit ρ b)
    (faith : Random.IsFaithful ρ) :
    Removes J Z R.reports ↔ pullback b Z = ⊥ :=
  removes_range.trans (refute_iff_removed (faithful μ fit) (hull_boolean fit) fit R.over
    (R.injective faith))

theorem induced_removes_iff {S : Set H} (h : Induced fit S) :
    Removes J Z S ↔ Solves (avoids J Z) S :=
  removes_on_charts (faithful μ fit) (hull_boolean fit) fit
    (((induced_iff fit).mp h).1.family fit) ((induced_iff fit).mp h).2

/-- Among feasible tasks this is the easiest one forcing removal
in every solution. The converse uses only solutions given by one integer. -/
theorem forces_removal {P : LowerSet H} (possible : Solves (P : Set H) Set.univ) :
    (∀ S, Refinement μ fit S → Solves (P : Set H) S → Removes J Z S) ↔ P ≤ avoids J Z := by
  constructor
  · intro h D d
    obtain ⟨S, ref, ok, _, tr⟩ := isolate (P := (P : Set H)) fit P.lower possible d
    apply (h S ref ok).charts_le (faithful μ fit) (hull_boolean fit) fit
    exact fun _ f => tr f D rfl
  rintro le S ref ⟨W, cov, ok⟩
  exact removes_of_solves (faithful μ fit) (hull_boolean fit) fit (ref.family fit)
    ⟨W, cov, fun i => ⟨(ok i).1, le (ok i).2⟩⟩

theorem labels_force_removal {P : LowerSet H} (possible : Solves (P : Set H) Set.univ) :
    (∀ S, ByLabel J (P : Set H) S → Removes J Z S) ↔ P ≤ avoids J Z := by
  constructor
  · intro h D d
    obtain ⟨S, label, _, tr⟩ := isolate_label J (hull_boolean fit) P.lower possible d
    apply (h S label).charts_le (faithful μ fit) (hull_boolean fit) fit
    exact fun _ f => tr f D rfl
  exact fun le S label => (forces_removal possible).mpr le S (label.decisions.refinement fit)
    label.solves

theorem original_removes :
    Removes J Z (Set.range J) ↔ Disjoint (Random.ran μ) Z := by
  rw [removes_range, resolution_iff_empty (faithful μ fit) (hull_boolean fit) zero_refute,
    refute_obstruction (b := SigmaFrameHom.id) fit (hull_boolean fit) (fun _ => rfl),
    eventOf.carrier_top, SigmaSublocale.pullback_id, ← disjoint_iff]

theorem refute_feasible :
    Solves (refute J Z : Set H) Set.univ ↔ μ.outerSub Z = 0 := by
  let idB := (SigmaFrameHom.id : H →σ H)
  have test : Solves (refute J Z : Set H) Set.univ ↔ ⊤ ∈ taskNucleus idB (refute J Z) := by
    constructor
    · rintro ⟨W, cov, ok⟩
      exact ⟨W, cov.ge, fun i => (refute J Z).lower inf_le_left (ok i).2⟩
    rintro ⟨W, cov, ok⟩
    exact ⟨W, top_unique cov, fun i => ⟨trivial, (refute J Z).lower (inf_top_eq _).ge (ok i)⟩⟩
  rw [test, full_iff_null zero_refute,
    refute_obstruction (b := SigmaFrameHom.id) fit (hull_boolean fit) (fun _ => rfl),
    eventOf.carrier_top, SigmaSublocale.pullback_id, Random.outerSub_ran_inf μ fit]

end
end LocaleLean.Integration.EventTask
