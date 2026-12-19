/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/

import LocaleLean.Integration.ClosedApproximation
import LocaleLean.Integration.ExactException

/-! # Obstructions given by countably many open conditions

Relative to the random part, an obstruction has a unique priority
class precisely when closed subevents suffice to detect contact with
it. For a regular countably based observer this always holds on a
countable intersection of opens. Thus no such nonempty sublocale
can lie in the overlap of opposite carriers.
-/

namespace LocaleLean.Integration.EventTask
open SigmaCompleteLattice SigmaValuation Conditioning
open SigmaSublocale (IsFitted openSub closedSub IsGDelta)
noncomputable section
universe u
variable {X : Type u} [SigmaFrame X] {μ : SigmaValuation X} [IsFiniteValuation μ]
  {fit : IsFitted X} {A D E : Hull μ fit} {Z Y : SigmaSublocale X}
local notation "H" => Hull μ fit
local notation "J" => embed μ fit
local notation "C" => carrier J
local notation "R" => Random.ran μ

/-- A contact with an event is already detected on some old
closed subevent. -/
def ClosedDetection (μ : SigmaValuation X) [IsFiniteValuation μ] (fit : IsFitted X)
    (Z : SigmaSublocale X) : Prop :=
  ∀ A : Hull μ fit, carrier (embed μ fit) A ⊓ Z ≠ ⊥ →
    ∃ U F, IsCompl (embed μ fit U) F ∧ F ≤ A ∧ carrier (embed μ fit) F ⊓ Z ≠ ⊥

theorem outside_iff_closed (leZ : Z ≤ R) (c : IsCompl A E) :
    A ∈ outside J Z ↔ ∀ U F, IsCompl (J U) F → F ≤ A → C F ⊓ Z = ⊥ := by
  rw [mem_outside c]
  constructor
  · intro sub U F d le
    have dis := d.le_left_iff.mpr (c.disjoint.symm.mono_right le)
    exact ((closedSub_isCompl_openSub U).disjoint.mono
      (carrier.le_closed_iff.mpr d.symm.disjoint)
      (sub.trans (carrier.le_open_iff.mpr dis))).eq_bot
  intro all
  apply fit
  intro U cover
  obtain ⟨F, d⟩ := complemented μ fit U
  have fa : F ≤ A := c.le_left_iff.mpr (d.symm.disjoint.mono_right
    (carrier.le_open_iff.mp cover))
  have zero := all U F d fa
  rw [eventOf.closed_carrier d, inf_assoc, inf_eq_right.mpr leZ] at zero
  exact (closedSub_isCompl_openSub U).disjoint_left_iff.mp
    (disjoint_iff.mpr (by rw [inf_comm]; exact zero))

theorem unique_iff_closed (le : Z ≤ R) :
    avoids J Z = outside J Z ↔ ClosedDetection μ fit Z := by
  constructor
  · intro h A hit
    by_contra! none
    obtain ⟨E, c⟩ := (hull_boolean fit).exists_isCompl A
    have avoids : A ∈ EventTask.avoids J Z :=
      h.ge ((outside_iff_closed le c).mpr none)
    exact hit (disjoint_iff.mp avoids)
  intro h
  refine le_antisymm (avoids_le_outside (hull_boolean fit)
    (le.trans eventOf.carrier_top.ge)) fun A a => ?_
  apply disjoint_iff.mpr
  by_contra bad
  obtain ⟨U, F, d, sub, hit⟩ := h A bad
  obtain ⟨E, c⟩ := (hull_boolean fit).exists_isCompl A
  exact hit ((outside_iff_closed le c).mp a U F d sub)

theorem ClosedDetection.join (h : ClosedDetection μ fit Z) (A : H) :
    sSup {Y | ∃ U F, IsCompl (J U) F ∧ F ≤ A ∧ Y = C F ⊓ Z} = C A ⊓ Z := by
  apply le_antisymm
  · apply sSup_le
    rintro _ ⟨_, _, _, sub, rfl⟩
    exact inf_le_inf_right _ (carrier.mono sub)
  apply fit
  intro V upper
  apply (openSub_isCompl_closedSub V).le_left_iff.mpr
  rw [disjoint_iff, inf_right_comm, inf_comm (C A)]
  obtain ⟨K, c⟩ := complemented μ fit V
  rw [← carrier.inf_closed J c]
  by_contra bad
  obtain ⟨U, F, d, sub, hit⟩ := h _ bad
  have le : C F ⊓ Z ≤ openSub V := by
    apply le_trans _ upper
    exact le_sSup ⟨U, F, d, sub.trans inf_le_left, rfl⟩
  exact hit (bot_unique ((le_inf le (inf_le_left.trans (carrier.le_closed_iff.mpr
    (c.symm.disjoint.mono_left (sub.trans inf_le_right))))).trans
    (openSub_isCompl_closedSub V).inf_eq_bot.le))

theorem closedDetection_iff_join :
    ClosedDetection μ fit Z ↔ ∀ A : H,
      sSup {Y | ∃ U F, IsCompl (J U) F ∧ F ≤ A ∧ Y = C F ⊓ Z} = C A ⊓ Z := by
  refine ⟨ClosedDetection.join, fun h A nz => ?_⟩
  by_contra! all
  apply nz
  rw [← h]
  apply bot_unique
  apply sSup_le
  rintro _ ⟨U, F, c, le, rfl⟩
  exact (all U F c le).le

/-- A sublocale inside a carrier has the same vanishing old opens
as the carrier of a subevent. -/
theorem same_vanishing (le : Y ≤ C A) (ne : Y ≠ ⊥) :
    ∃ D ≤ A, D ≠ ⊥ ∧ ∀ V, J V ⊓ D = ⊥ ↔ Y.rel V ⊥ := by
  obtain ⟨W, z, max⟩ := largest_vanishing (faithful μ fit) J Y
  obtain ⟨K, c⟩ := complemented μ fit W
  have test (V : X) : J V ⊓ (A ⊓ K) = ⊥ ↔ Y.rel V ⊥ := by
    rw [← inf_assoc]
    exact ⟨fun e => vanishes_of_le le z (c.inf_right_eq_bot_iff.mp e), fun h =>
      (c.disjoint.mono_left (inf_le_left.trans (max _ h))).eq_bot⟩
  refine ⟨_, inf_le_left, fun e => ne ?_, test⟩
  have all (V) : Y.rel V ⊥ := (test V).mp (by rw [e, inf_bot_eq])
  exact bot_unique (fun V W _ => Y.trans (all V) (Y.symm (all W)))

theorem same_vanishing_dense (eq : ∀ V, J V ⊓ D = ⊥ ↔ Y.rel V ⊥)
    {U : X} (sub : Y ≤ openSub U) : DenseOn J D (J U) := by
  intro V ne miss
  apply ne
  apply (eq _).mpr
  apply Y.trans (b := V ⊓ U)
  · exact sub _ _ (show V ⊓ U = V ⊓ U ⊓ U by rw [inf_assoc, inf_idem])
  apply (eq _).mp
  rw [map_inf, inf_right_comm, miss]

/-- Every contact with countably many open requirements has a
nonempty clear witness from an old closed subevent. -/
theorem closed_witness [IsRegularσFrame X] (basis : Certification.HasBasis X)
    (g : IsGDelta Z) (hit : C A ⊓ Z ≠ ⊥) :
    ∃ U F, IsCompl (J U) F ∧ F ≤ A ∧ F ≠ ⊥ ∧ clearCongr (vanishing J F) ≤ Z := by
  obtain ⟨V, rfl⟩ := g
  obtain ⟨D, le, ne, eq⟩ := same_vanishing inf_le_left hit
  obtain ⟨U, F, c, small, nz, dense⟩ := closed_preserving_ne basis (fun n => J (V n))
    (fun n => same_vanishing_dense eq (inf_le_right.trans (SigmaSublocale.iInf_le _ n))) ne
  refine ⟨U, F, c, small.trans le, nz, ?_⟩
  apply SigmaSublocale.le_iInf
  intro n
  exact (dense n).clear

theorem gdelta_detection [IsRegularσFrame X] (basis : Certification.HasBasis X)
    (g : IsGDelta Z) : ClosedDetection μ fit Z := by
  intro A hit
  obtain ⟨U, F, c, le, ne, sub⟩ := closed_witness basis g hit
  exact ⟨U, F, c, le, fun e => clear_ne_bot J ne
    (bot_unique ((le_inf (clear_le_carrier F) sub).trans e.le))⟩

theorem ClosedDetection.restrict (h : ClosedDetection μ fit Z) :
    ClosedDetection μ fit (Z ⊓ R) := by
  have e (A : H) : C A ⊓ (Z ⊓ R) = C A ⊓ Z := by
    rw [inf_comm Z, ← inf_assoc, inf_eq_left.mpr (eventOf.carrier_le_ran _)]
  intro A hit
  simp only [e] at hit ⊢
  exact h A hit

theorem gdelta_unique [IsRegularσFrame X] (basis : Certification.HasBasis X) (g : IsGDelta Z) :
    avoids J (Z ⊓ R) = outside J (Z ⊓ R) :=
  (unique_iff_closed inf_le_right).mpr (gdelta_detection basis g).restrict

theorem overlap_no_gdelta [IsRegularσFrame X] (basis : Certification.HasBasis X)
    (g : IsGDelta Z) (c : IsCompl A E) (le : Z ⊓ R ≤ C A ⊓ C E) :
    Z ⊓ R = ⊥ := by
  have out : A ∈ outside J (Z ⊓ R) := (mem_outside c).mpr (le.trans inf_le_right)
  rw [← gdelta_unique basis g] at out
  exact Disjoint.eq_bot_of_le (Disjoint.symm out) (le.trans inf_le_left)

end
end LocaleLean.Integration.EventTask
