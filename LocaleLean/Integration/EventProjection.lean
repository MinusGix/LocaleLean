/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/

import LocaleLean.Integration.EventCarrier
import LocaleLean.Integration.CommonRandom

/-! # Sublocales and measured events

Project a σ-sublocale to the Boolean hull by taking the complement
of its class in the dual quotient. The left adjoint is the carrier
of the event. The projection preserves arbitrary meets and countable
joins, the carrier preserves arbitrary joins. Neither direction
requires the original valuation to be faithful.
-/

namespace LocaleLean.Integration.Conditioning
open SigmaCompleteLattice SigmaValuation
open SigmaSublocale (IsFitted openSub closedSub)
noncomputable section
universe u
variable {X : Type u} [SigmaFrame X] {μ : SigmaValuation X} [IsFiniteValuation μ]
  {fit : IsFitted X}

def exterior (μ : SigmaValuation X) [IsFiniteValuation μ] (fit : IsFitted X)
    (Z : SigmaSublocale X) : Hull μ fit :=
  SigmaSublocale.Quotient.mk _ (OrderDual.toDual Z)

def eventOf (μ : SigmaValuation X) [IsFiniteValuation μ] (fit : IsFitted X)
    (Z : SigmaSublocale X) : Hull μ fit :=
  ((hull_boolean fit).exists_isCompl (exterior μ fit Z)).choose

namespace eventOf

local notation "H" => Hull μ fit
local notation "J" => embed μ fit
local notation "π" => eventOf μ fit
local notation "C" => carrier (embed μ fit)
variable {D E : Hull μ fit} {Y Z : SigmaSublocale X}

theorem pair (Z : SigmaSublocale X) : IsCompl (exterior μ fit Z) (π Z) :=
  ((hull_boolean fit).exists_isCompl (exterior μ fit Z)).choose_spec

theorem mass_eq (Z : SigmaSublocale X) : mass μ fit (π Z) = μ.outerSub Z := by
  have top : mass μ fit ⊤ = μ ⊤ := by simpa using mass_embed μ fit ⊤
  have h := (mass μ fit).map_sup_of_Disjoint (pair Z).disjoint
  rw [(pair Z).sup_eq_top, top] at h
  exact WithTop.add_left_cancel ((mass μ fit).measure_ne_top (exterior μ fit Z))
    (h.symm.trans (tsub_add_cancel_of_le (μ.outerSub_le_top Z)).symm)

theorem mono : Monotone (eventOf μ fit) := by
  intro Y Z h
  have ext : exterior μ fit Z ≤ exterior μ fit Y :=
    SigmaSublocale.Quotient.mk_le_mk_of_le h
  exact (pair Z).disjoint_left_iff.mp ((pair Y).symm.disjoint.mono_right ext)

theorem inf (Y Z : SigmaSublocale X) : π (Y ⊓ Z) = π Y ⊓ π Z :=
  (pair (Y ⊓ Z)).right_unique ((pair Y).sup_inf (pair Z))

theorem sup (Y Z : SigmaSublocale X) : π (Y ⊔ Z) = π Y ⊔ π Z :=
  (pair (Y ⊔ Z)).right_unique ((pair Y).inf_sup (pair Z))

theorem of_open (U : X) : π (openSub U) = J U := by
  apply (pair (openSub U)).right_unique
  exact ⟨disjoint_iff.mpr (congrArg (exterior μ fit)
    (SigmaSublocale.openSub_sup_closedSub U)), codisjoint_iff.mpr
    (congrArg (exterior μ fit) (SigmaSublocale.openSub_inf_closedSub_eq_bot U))⟩

theorem of_closed (U : X) : IsCompl (J U) (π (closedSub U)) := pair _

/-- The projection is the largest event carried entirely by Z. -/
theorem gc : GaloisConnection (carrier J) (eventOf μ fit) := by
  intro D Z
  constructor
  · intro sub
    suffices e : π Z = π Z ⊔ D from le_sup_right.trans e.ge
    apply faithful μ fit _ _ le_sup_left
    refine le_antisymm ((mass μ fit).mono le_sup_left) ?_
    rw [mass_eq]
    apply le_iInf₂
    intro U h
    change Z ≤ openSub U at h
    change _ ≤ μ U
    rw [← mass_embed μ fit U]
    exact (mass μ fit).mono (sup_le ((mono h).trans (of_open U).le)
      (carrier.le_open_iff.mp (sub.trans h)))
  intro le
  apply fit Z
  intro U h
  exact carrier.le_open_iff.mpr (le.trans ((mono h).trans (of_open U).le))

theorem of_carrier (D : H) : π (C D) = D := by
  refine le_antisymm ?_ (gc.le_u_l _)
  obtain ⟨E, c⟩ := (hull_boolean fit).exists_isCompl D
  obtain ⟨U, F, pair, eq⟩ := (hull_covers fit).normal_form
    (faithful μ fit) (complemented μ fit) E
  rw [← c.inf_right_eq_bot_iff, ← eq, SigmaFrame.inf_σSup_eq]
  apply bot_unique
  apply σSup_le
  intro i
  have sub : D ≤ J (U i) := (pair i).disjoint_right_iff.mp
    (c.disjoint.mono_right ((le_σSup F i).trans eq.le))
  have le := mono (μ := μ) (fit := fit) (carrier.le_open_iff.mpr sub)
  exact ((pair i).disjoint.mono_left (le.trans (of_open (U i)).le)).le_bot

theorem carrier_le_iff : C D ≤ C E ↔ D ≤ E := by
  rw [gc _ _, of_carrier]

theorem carrier_mass (D : H) : μ.outerSub (C D) = mass μ fit D := by
  rw [← mass_eq (fit := fit), of_carrier]

theorem carrier_top : C ⊤ = Random.ran μ := by
  apply (SigmaSublocale.isFitted_eq_iff fit _ _).mpr
  intro U
  rw [carrier.le_open_iff, Random.ran_le_openSub_iff μ fit U,
    ← mass_embed μ fit U, top_le_iff]
  have top : mass μ fit ⊤ = μ ⊤ := by simpa using mass_embed μ fit ⊤
  rw [← top]
  exact ⟨fun e => congrArg _ e, faithful μ fit _ _ le_top⟩

theorem ran : π (Random.ran μ) = ⊤ := by
  rw [← carrier_top (fit := fit), of_carrier]

theorem null_iff : π Z = ⊥ ↔ μ.outerSub Z = 0 := by
  rw [← mass_eq (fit := fit), ← (mass μ fit).map_bot]
  exact ⟨fun e => congrArg _ e, fun e => (faithful μ fit _ _ bot_le e.symm).symm⟩

theorem overlap_null (d : Disjoint D E) :
    μ.outerSub (C D ⊓ C E) = 0 := by
  rw [← null_iff (fit := fit), inf, of_carrier, of_carrier, d.eq_bot]

theorem no_law_on_overlap (d : Disjoint D E) :
    ¬ ∃ ν : SigmaValuation (C D ⊓ C E).Quotient, IsProbabilityValuation ν :=
  (Random.null_inside_ran_iff_no_probability μ fit _
    (inf_le_left.trans ((carrier.mono le_top).trans carrier_top.le))).mp (overlap_null d)

theorem countable_join (Z : ℕ → SigmaSublocale X) :
    π (σSup Z) = σSup (fun n => π (Z n)) := by
  have le : σSup (fun n => π (Z n)) ≤ π (σSup Z) :=
    σSup_le _ _ fun i => mono (le_σSup Z i)
  have bound (n) : π (partialSup Z n) ≤ σSup (fun k => π (Z k)) := by
    induction n with
    | zero => rw [partialSup_zero, null_iff.mpr μ.outerSub_bot]; exact bot_le
    | succ n ih =>
      rw [partialSup_succ, sup]
      exact sup_le (le_σSup (fun k => π (Z k)) n) ih
  symm
  apply faithful μ fit _ _ le
  refine le_antisymm ((mass μ fit).mono le) ?_
  rw [mass_eq, σSup_eq_σSup_partialSup Z, μ.outerSub_σcontinuous (partialSup_mono Z)]
  exact iSup_le fun n => (mass_eq (μ := μ) (fit := fit) _).ge.trans ((mass μ fit).mono (bound n))

/-- The original open and closed sublocales, restricted to Ran. -/
theorem open_carrier (U : X) : C (J U) = openSub U ⊓ Random.ran μ := by
  rw [← carrier_top (fit := fit), ← carrier.inf_open, top_inf_eq]

theorem closed_carrier {U : X} (c : IsCompl (J U) D) :
    C D = closedSub U ⊓ Random.ran μ := by
  rw [← carrier_top (fit := fit), ← carrier.inf_closed _ c, top_inf_eq]

theorem supplement (c : IsCompl D E) :
    Random.ran μ ≤ C D ⊔ Z ↔ C E ≤ Z := by
  constructor
  · intro le
    have eq := mono (μ := μ) (fit := fit) le
    rw [ran, sup, of_carrier] at eq
    exact (gc _ _).mpr (Disjoint.left_le_of_le_sup_right
      (le_top.trans (eq.trans (sup_comm _ _).le)) c.symm.disjoint)
  intro le
  rw [← carrier_top (fit := fit), ← c.sup_eq_top, carrier.sup]
  exact sup_le_sup_left le _

theorem least_representative (D : H) :
    IsLeast {Z | π Z = D} (C D) :=
  ⟨of_carrier D, fun _ e => (gc _ _).mpr (Eq.ge e)⟩

theorem carrier_le_ran (D : H) : C D ≤ Random.ran μ :=
  (carrier.mono le_top).trans carrier_top.le

/-- Arbitrary joins and meets in the directions given by adjunction. -/
theorem join_carrier {ι : Sort*} (f : ι → H) :
    letI : Order.Frame H := by
      let _ := subcover (faithful μ fit)
      exact CountableSubcoverProperty.toFrame
    C (⨆ i, f i) = ⨆ i, C (f i) := by
  let _ := subcover (faithful μ fit)
  let _ : Order.Frame H := CountableSubcoverProperty.toFrame
  exact gc.l_iSup

theorem meet_event {ι : Sort*} (f : ι → SigmaSublocale X) :
    letI : Order.Frame H := by
      let _ := subcover (faithful μ fit)
      exact CountableSubcoverProperty.toFrame
    π (⨅ i, f i) = ⨅ i, π (f i) := by
  let _ := subcover (faithful μ fit)
  let _ : Order.Frame H := CountableSubcoverProperty.toFrame
  exact gc.u_iInf

end eventOf
end
end LocaleLean.Integration.Conditioning
