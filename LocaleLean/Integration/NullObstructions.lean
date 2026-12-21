/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/

import LocaleLean.Integration.ObstructionInterval
import LocaleLean.Integration.LogicJoins

/-! # Which failures disappear in the probability algebra?

A full-information answer is available iff the priority obstruction
is null. Every null sublocale of Ran occurs as such a failure. Hence
the task calculus respects all joins of fitted observers exactly when
the random part contains no nonzero null sublocale.
-/

namespace LocaleLean.Integration.EventTask
open SigmaCompleteLattice SigmaValuation Conditioning TailLaw
open SigmaSublocale (IsFitted)
noncomputable section
universe u
variable {X : Type u} [SigmaFrame X] {μ : SigmaValuation X} [IsFiniteValuation μ]
  {fit : IsFitted X} {D E : Hull μ fit} {P : LowerSet (Hull μ fit)} {Z : SigmaSublocale X}

local notation "H" => Hull μ fit
local notation "J" => embed μ fit
local notation "C" => carrier (embed μ fit)
local notation "π" => eventOf μ fit
local notation "fullLogic" => taskNucleus (SigmaFrameHom.id : H →σ H)

/-- The projection of the obstruction is exactly the part of D
uncovered by all answers in the Boolean algebra. -/
theorem le_event_obstruction (p : ⊥ ∈ P) :
    E ≤ π (obstruction J P D) ↔ E ≤ D ∧ ∀ A ∈ P, Disjoint E A := by
  rw [← eventOf.gc _ _]
  constructor
  · intro le
    refine ⟨eventOf.carrier_le_iff.mp (le.trans (obstruction_le_carrier p)), fun A a => ?_⟩
    obtain ⟨F, c⟩ := (hull_boolean fit).exists_isCompl A
    exact c.disjoint_left_iff.mpr
      ((eventOf.carrier_le_iff.mp (le.trans (obstruction_le a c))).trans inf_le_right)
  rintro ⟨sub, dis⟩
  exact le_obstruction.mpr fun A a F c =>
    carrier.mono (le_inf sub (c.disjoint_left_iff.mp (dis _ a)))

theorem full_iff_null (p : ⊥ ∈ P) : D ∈ fullLogic P ↔ μ.outerSub (obstruction J P D) = 0 := by
  rw [full_iff_pieces (faithful μ fit) (hull_boolean fit) p, ← eventOf.null_iff (fit := fit)]
  constructor
  · intro h
    by_contra nz
    obtain ⟨sub, dis⟩ := (le_event_obstruction (D := D) p).mp le_rfl
    obtain ⟨A, le, ne, a⟩ := h _ sub nz
    exact ne ((dis _ a).symm.eq_bot_of_le le)
  intro e F sub nz
  by_contra none
  apply nz
  apply bot_unique
  rw [← e, le_event_obstruction p]
  refine ⟨sub, fun A a => disjoint_iff.mpr (Classical.byContradiction fun nonempty =>
    none ⟨F ⊓ A, inf_le_left, nonempty, P.lower inf_le_right a⟩)⟩

theorem obstruction_le_ran (p : ⊥ ∈ P) : obstruction J P D ≤ Random.ran μ :=
  (obstruction_le_carrier p).trans (eventOf.carrier_le_ran D)

theorem full_iff_no_law (p : ⊥ ∈ P) :
    D ∈ fullLogic P ↔ ¬ ∃ ν : SigmaValuation (obstruction J P D).Quotient,
      IsProbabilityValuation ν :=
  (full_iff_null p).trans (Random.null_inside_ran_iff_no_probability μ fit _
    (obstruction_le_ran p))

theorem fullPieces_iff_no_null :
    FullPieces J ↔ ∀ Z ≤ Random.ran μ, μ.outerSub Z = 0 → Z = ⊥ := by
  constructor
  · intro h Z le zero
    have sub : Z ≤ C ⊤ := le.trans eventOf.carrier_top.ge
    have top : ⊤ ∈ fullLogic (avoids J Z) :=
      (full_iff_null zero_avoids).mpr (by rw [obstruction_avoids fit (hull_boolean fit) sub, zero])
    have small : Disjoint (C ⊤) Z := by
      change ⊤ ∈ avoids J Z
      rw [← avoids_fixed (faithful μ fit) (hull_boolean fit)]
      exact h.full_le J _ top
    exact small.symm.eq_bot_of_le sub
  intro h
  apply fullPieces_of_le J (faithful μ fit) (hull_boolean fit)
  intro P D ok
  have p := (task_le_resolution (SigmaFrameHom.id : H →σ H) P ok).1
  exact (resolution_iff_empty (faithful μ fit) (hull_boolean fit) p).mpr
    (h _ (obstruction_le_ran p) ((full_iff_null p).mp ok))

theorem joins_iff_no_null :
    (∀ T : Set (Observer μ fit),
      logic (sSup T) = taskNucleus J ⊔ sSup (logic '' T)) ↔
    ∀ Z ≤ Random.ran μ, μ.outerSub Z = 0 → Z = ⊥ :=
  joins_iff_fullPieces.trans fullPieces_iff_no_null

theorem fullPieces_iff_laws :
    FullPieces J ↔ ∀ Z ≤ Random.ran μ, Z ≠ ⊥ →
      ∃ ν : SigmaValuation Z.Quotient, IsProbabilityValuation ν := by
  rw [fullPieces_iff_no_null]
  apply forall_congr'
  intro Z
  apply forall_congr'
  intro le
  rw [Random.null_inside_ran_iff_no_probability μ fit Z le]
  exact ⟨fun h ne => Classical.byContradiction fun no => ne (h no),
    fun h no => Classical.byContradiction fun ne => no (h ne)⟩

theorem FullPieces.recover (h : FullPieces J) (le : Z ≤ Random.ran μ) : C (π Z) = Z := by
  obtain ⟨E, c⟩ := (hull_boolean fit).exists_isCompl (π Z)
  have empty : Z ⊓ C E = ⊥ := by
    apply fullPieces_iff_no_null.mp h _ (inf_le_left.trans le)
    rw [← eventOf.null_iff (fit := fit), eventOf.inf, eventOf.of_carrier, c.inf_eq_bot]
  rw [← eventOf.carrier_top (fit := fit), ← c.sup_eq_top, carrier.sup] at le
  exact le_antisymm (eventOf.gc.l_u_le Z)
    (Disjoint.left_le_of_le_sup_right le (disjoint_iff.mpr empty))

theorem fullPieces_iff_carriers :
    FullPieces J ↔ ∀ Z ≤ Random.ran μ, ∃ D, C D = Z := by
  refine ⟨fun h _ le => ⟨_, h.recover le⟩, fun h => fullPieces_iff_no_null.mpr ?_⟩
  intro Z le zero
  obtain ⟨D, rfl⟩ := h _ le
  rw [← eventOf.null_iff (fit := fit), eventOf.of_carrier] at zero
  rw [zero, carrier.bot]

def FullPieces.carrierIso (h : FullPieces J) : H ≃o Set.Iic (Random.ran μ) where
  toFun D := ⟨C D, eventOf.carrier_le_ran _⟩
  invFun Z := π Z.1
  left_inv D := eventOf.of_carrier D
  right_inv Z := Subtype.ext (h.recover Z.2)
  map_rel_iff' := eventOf.carrier_le_iff

/-- Complementation in the *relative* lattice of sublocales of Ran. -/
theorem fullPieces_iff_complemented :
    FullPieces J ↔ ∀ Z ≤ Random.ran μ, ∃ Y, Z ⊔ Y = Random.ran μ ∧ Z ⊓ Y = ⊥ := by
  constructor
  · intro h Z le
    obtain ⟨D, rfl⟩ := fullPieces_iff_carriers.mp h _ le
    obtain ⟨E, c⟩ := (hull_boolean fit).exists_isCompl D
    refine ⟨C E, by rw [← carrier.sup, c.sup_eq_top, eventOf.carrier_top], ?_⟩
    exact fullPieces_iff_no_null.mp h _ (inf_le_left.trans le) (eventOf.overlap_null c.disjoint)
  intro all
  apply fullPieces_iff_no_null.mpr
  intro Z le zero
  obtain ⟨Y, cov, dis⟩ := all Z le
  have e := congrArg (eventOf μ fit) cov
  rw [eventOf.sup, (eventOf.null_iff (fit := fit)).mpr zero, bot_sup_eq, eventOf.ran] at e
  have sub : C ⊤ ≤ Y := (eventOf.gc _ _).mpr e.ge
  exact (disjoint_iff.mpr dis).eq_bot_of_le (le.trans (eventOf.carrier_top.ge.trans sub))

end
end LocaleLean.Integration.EventTask
