/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.ConditioningCalibration
import LocaleLean.Integration.Maximal

/-! # Countable normal forms in the measured refinement

Every test is a countable join of complements of old opens. Cover these
pieces by old opens with summably small errors. Complementing those covers
gives a disjoint test exhausting the missing mass. Faithfulness turns
exhaustion into an exact complement.
-/

open scoped LocaleIntegral ENNReal
namespace LocaleLean.Integration.Conditioning
open SigmaValuation SigmaCompleteLattice
open SigmaSublocale (IsFitted)
noncomputable section
universe u v
variable {X Y : Type u} [SigmaFrame X] [SigmaFrame Y]
  {ν : SigmaValuation Y} [IsFiniteValuation ν]

private theorem exhaust (hν : Random.IsFaithful ν) {a b : Y} (le : a ≤ b)
    (err : ∀ δ : ℝ, 0 < δ → ∃ W, (ν W).toReal < δ ∧ b ≤ a ⊔ W) : a = b := by
  apply hν a b le
  apply le_antisymm (ν.mono le)
  rw [← ENNReal.toReal_le_toReal (ν.measure_ne_top _) (ν.measure_ne_top _)]
  apply le_of_forall_pos_le_add
  intro δ hd
  obtain ⟨W, hw, h⟩ := err δ hd
  have ne := ENNReal.add_ne_top.mpr ⟨ν.measure_ne_top a, ν.measure_ne_top W⟩
  refine (ENNReal.toReal_mono ne ((ν.mono h).trans (ν.map_sup a W))).trans ?_
  exact ENNReal.toReal_add_le.trans (add_le_add_right hw.le _)

/-- An old test can cover the outside of any new test with arbitrarily
small overlap. Only this property of the hull is needed below. -/
def CoversOutside (h : X →σ Y) (ν : SigmaValuation Y) : Prop :=
  ∀ A, ∀ ε : ℝ≥0∞, 0 < ε → ∃ U, A ⊔ h U = ⊤ ∧ ν (A ⊓ h U) < ε

namespace CoversOutside
variable {h : X →σ Y} (cover : CoversOutside h ν)
  (hν : Random.IsFaithful ν) (dec : ∀ U, IsComplemented (h U))

include cover dec hν in
/-- The pointfree analogue of an Fσ representative, as an exact equality. -/
theorem normal_form (A : Y) :
    ∃ (U : ℕ → X) (V : ℕ → Y), (∀ n, IsCompl (h (U n)) (V n)) ∧ σSup V = A := by
  have aux (n : ℕ) := cover A (ENNReal.ofReal (1 / ((n : ℝ) + 1)))
    (ENNReal.ofReal_pos.mpr (by positivity))
  choose U ht he using aux
  choose V hv using fun n => dec (U n)
  refine ⟨U, V, hv, exhaust hν (σSup_le V A fun n => ?_) ?_⟩
  · have a := (hv n).symm.inf_left_le_of_le_sup_right (a := ⊤) (ht n).ge
    rwa [top_inf_eq] at a
  intro δ hd
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hd
  refine ⟨A ⊓ h (U n), (ENNReal.toReal_lt_of_lt_ofReal (he n)).trans hn, ?_⟩
  rw [sup_comm]
  exact ((hv n).le_sup_right_iff_inf_left_le.mpr le_rfl).trans
    (sup_le_sup_left (le_σSup V n) _)

/-- Approximation from above with an open error witness. -/
private def Outer (h : X →σ Y) (ν : SigmaValuation Y) (A : Y) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ W, (ν W).toReal < δ ∧ ∃ U, A ≤ h U ∧ h U ≤ A ⊔ W

omit [IsFiniteValuation ν] in
include cover in
private theorem outer_piece {A B : Y} (c : IsCompl A B) : Outer h ν B := by
  intro δ hd
  obtain ⟨U, ht, he⟩ := cover A _ (ENNReal.ofReal_pos.mpr hd)
  refine ⟨A ⊓ h U, ENNReal.toReal_lt_of_lt_ofReal he, U, ?_, ?_⟩
  · rw [sup_comm] at ht
    have a := c.symm.inf_left_le_of_le_sup_right (a := ⊤) ht.ge
    rwa [top_inf_eq] at a
  · rw [sup_comm, inf_comm]
    exact c.le_sup_right_iff_inf_left_le.mpr le_rfl

private theorem outer_join {f : ℕ → Y} (hf : ∀ n, Outer h ν (f n)) :
    Outer h ν (σSup f) := by
  intro δ hd
  obtain ⟨W, hw, good⟩ := ObservationFiltration.small_union (μ := ν) hd
    (fun n V => ∃ U, f n ≤ h U ∧ h U ≤ f n ⊔ V) hf
  choose V hv U ha hb using good
  refine ⟨W, hw, σSup U, ?_⟩
  rw [h.map_σSup]
  exact ⟨σSup_le _ _ fun n => (ha n).trans (le_σSup (fun i => h (U i)) n),
    σSup_le _ _ fun n => (hb n).trans (sup_le_sup (le_σSup f n) (hv n))⟩

include cover dec hν in
theorem outer (A : Y) (δ : ℝ) (hd : 0 < δ) :
    ∃ W, (ν W).toReal < δ ∧ ∃ U, A ≤ h U ∧ h U ≤ A ⊔ W := by
  obtain ⟨U, V, c, rfl⟩ := cover.normal_form hν dec A
  exact outer_join (fun n => cover.outer_piece (c n)) δ hd

include cover dec hν in
/-- Deciding the old tests suffices to decide all new ones. -/
theorem boolean : ComplementedLattice Y := by
  constructor
  intro A
  choose W hw U ha hb using fun n : ℕ => cover.outer hν dec A (1 / ((n : ℝ) + 1))
    (by positivity)
  choose V hv using fun n => dec (U n)
  refine ⟨σSup V, disjoint_iff.mpr ?_, codisjoint_iff.mpr ?_⟩
  · rw [SigmaFrame.inf_σSup_eq]
    exact bot_unique (σSup_le _ _ fun n => ((hv n).disjoint.mono_left (ha n)).le_bot)
  apply exhaust hν le_top
  intro δ hd
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hd
  refine ⟨W n, (hw n).trans hn, ?_⟩
  rw [sup_right_comm]
  exact (hv n).sup_eq_top.ge.trans (sup_le_sup (hb n) (le_σSup V n))

end CoversOutside

variable {μ : SigmaValuation X} [IsFiniteValuation μ] {ι : Type v}
  (fit : IsFitted X) (s : ι → L¹ₗ μ)

theorem hull_covers : CoversOutside (embed μ fit) (mass μ fit) :=
  fun A _ he => hull_cover fit A he

theorem space_covers : CoversOutside (base fit s) (law fit s) :=
  fun A _ he => approximate_complement fit s A he

theorem hull_boolean : ComplementedLattice (Hull μ fit) :=
  (hull_covers fit).boolean (faithful μ fit) (complemented μ fit)

theorem space_boolean (dec : ∀ U, IsComplemented (base fit s U)) :
    ComplementedLattice (Space fit s) :=
  (space_covers fit s).boolean (law_faithful fit s) dec

/-- A family reaches the whole measured hull exactly when it decides every old open. -/
theorem incl_bijective_iff :
    Function.Bijective (incl fit s) ↔ ∀ U, IsComplemented (base fit s U) := by
  constructor
  · rintro ⟨inj, surj⟩ U
    obtain ⟨V, c⟩ := complemented μ fit U
    obtain ⟨W, rfl⟩ := surj V
    refine ⟨W, disjoint_iff.mpr (inj ?_), codisjoint_iff.mpr (inj ?_)⟩
    · rw [map_inf, SigmaFrameHom.map_bot]
      exact c.inf_eq_bot
    · rw [SigmaFrameHom.map_sup, SigmaFrameHom.map_top]
      exact c.sup_eq_top
  intro dec
  refine ⟨incl_injective fit s, fun A => ?_⟩
  obtain ⟨U, V, hv, rfl⟩ :=
    (hull_covers fit).normal_form (faithful μ fit) (complemented μ fit) A
  choose W hw using fun n => dec (U n)
  refine ⟨σSup W, ?_⟩
  rw [SigmaFrameHom.map_σSup]
  apply congrArg σSup
  funext n
  apply IsCompl.right_unique _ (hv n)
  change IsCompl (incl fit s (base fit s (U n))) (incl fit s (W n))
  exact ⟨disjoint_iff.mpr (by rw [← map_inf, (hw n).inf_eq_bot, SigmaFrameHom.map_bot]),
    codisjoint_iff.mpr (by rw [← SigmaFrameHom.map_sup, (hw n).sup_eq_top,
      SigmaFrameHom.map_top])⟩

end
end LocaleLean.Integration.Conditioning
