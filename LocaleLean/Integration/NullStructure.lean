/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.ConditioningNormalForm
import LocaleLean.Congruence.Frame
import LocaleLean.SublocaleOfSublocale

/-! # Closed pieces of sublocales and the meaning of measure zero

Relative to Ran, positive outer mass always has a closed witness. This
makes nullity intrinsic on a faithful fitted space. More generally the
order of random sublocales records absolute continuity on all sublocales.
-/

open scoped ENNReal
namespace Random
open SigmaValuation SigmaSublocale LocaleLean.Integration.Conditioning
noncomputable section
variable {X : Type*} [SigmaFrame X] (μ : SigmaValuation X) [IsFiniteValuation μ]
  (fit : IsFitted X)

include fit in
theorem outerSub_ran_inf (Z : SigmaSublocale X) :
    μ.outerSub (ran μ ⊓ Z) = μ.outerSub Z := by
  have h := μ.outerSub_modular fit (ran μ) Z
  have a : μ.outerSub (ran μ ⊔ Z) = μ ⊤ :=
    le_antisymm (μ.outerSub_le_top _) ((ran_measure μ fit).ge.trans (μ.outerSub_mono le_sup_left))
  rw [a, ran_measure μ fit] at h
  exact WithTop.add_left_cancel (μ.measure_ne_top _) h.symm

include fit in
/-- The approximation is inside Z in the actual sublocale order.
The approximant is closed relative to Ran, with arbitrarily small loss. -/
theorem inner_closed (Z : SigmaSublocale X) {ε : ℝ≥0∞} (he : 0 < ε) :
    ∃ U, ran μ ⊓ closedSub U ≤ Z ∧
      μ.outerSub Z < μ.outerSub (ran μ ⊓ closedSub U) + ε := by
  let A : Hull μ fit := SigmaSublocale.Quotient.mk _ (OrderDual.toDual Z)
  have := hull_boolean (μ := μ) fit
  obtain ⟨B, c⟩ := exists_isCompl A
  have top : mass μ fit ⊤ = μ ⊤ := by simpa using mass_embed μ fit ⊤
  have eq : mass μ fit B = μ.outerSub Z := by
    have h := (mass μ fit).map_sup_of_Disjoint c.disjoint
    rw [c.sup_eq_top, top] at h
    exact WithTop.add_left_cancel ((mass μ fit).measure_ne_top A)
      (h.symm.trans (tsub_add_cancel_of_le (μ.outerSub_le_top Z)).symm)
  obtain ⟨U, cover, cheap⟩ := hull_cover fit B he
  have a : A ≤ embed μ fit U := c.left_le_iff.mpr (codisjoint_iff.mpr
    ((sup_comm _ _).trans cover))
  refine ⟨U, fit Z _ (fun V hv => ?_), ?_⟩
  · have bot : Z ⊓ closedSub V = ⊥ := bot_unique
      ((inf_le_inf_right _ hv).trans (openSub_inf_closedSub_eq_bot V).le)
    have t : A ⊔ embed μ fit V = ⊤ :=
      congrArg (fun W => SigmaSublocale.Quotient.mk (Reduction.rel (dualMass μ fit))
        (OrderDual.toDual W)) bot
    have u : embed μ fit (V ⊔ U) = ⊤ := by
      rw [SigmaFrameHom.map_sup, sup_comm]
      exact top_unique (t.ge.trans (sup_le_sup a le_rfl))
    apply (closedSub_isCompl_openSub U).inf_left_le_of_le_sup_right
    rw [← openSub_sup, ran_le_openSub_iff μ fit, ← mass_embed μ fit, u, top]
  · have d := (mass μ fit).modular B (embed μ fit U)
    rw [eq, cover, top, mass_embed] at d
    rw [outerSub_ran_inf μ fit, μ.outerSub_closedSub fit]
    apply (ENNReal.add_lt_add_iff_right (μ.measure_ne_top U)).mp
    rw [d, add_right_comm, tsub_add_cancel_of_le (μ.le_map_top U)]
    exact (ENNReal.add_lt_add_iff_left (μ.measure_ne_top _)).mpr cheap

include fit in
/-- A positive sublocale contains a nonempty relatively closed part of Ran. -/
theorem null_iff_no_relative_closed (Z : SigmaSublocale X) :
    μ.outerSub Z = 0 ↔ ∀ U, ran μ ⊓ closedSub U ≤ Z → μ U = μ ⊤ := by
  constructor
  · intro h U le
    have z := (μ.outerSub_mono le).trans h.le
    rw [outerSub_ran_inf μ fit, μ.outerSub_closedSub fit, nonpos_iff_eq_zero,
      tsub_eq_zero_iff_le] at z
    exact le_antisymm (μ.le_map_top _) z
  · intro h
    by_contra bad
    obtain ⟨U, le, lt⟩ := inner_closed μ fit Z (pos_iff_ne_zero.mpr bad)
    rw [outerSub_ran_inf μ fit, μ.outerSub_closedSub fit, h U le, tsub_self, zero_add] at lt
    exact lt_irrefl _ lt

include fit in
/-- On a faithful space the criterion contains no numerical quantities.
Even a dense sublocale may contain no nonempty closed sublocale. -/
theorem null_iff_no_closed (faith : IsFaithful μ) (Z : SigmaSublocale X) :
    μ.outerSub Z = 0 ↔ ∀ U, closedSub U ≤ Z → U = ⊤ := by
  rw [null_iff_no_relative_closed μ fit, (ran_eq_top_iff μ fit).mpr faith]
  simp only [top_inf_eq]
  exact ⟨fun h U le => faith _ _ le_top (h U le), fun h U le => congrArg μ (h U le)⟩

variable (ν : SigmaValuation X) [IsFiniteValuation ν]

include fit in
/-- Inclusion of random sublocales tests only which opens have full mass. -/
theorem ran_le_iff_full :
    ran ν ≤ ran μ ↔ ∀ U, μ U = μ ⊤ → ν U = ν ⊤ := by
  rw [isFitted_le_iff fit]
  simp only [ran_le_openSub_iff _ fit]

/-- The sum is used to obtain a common reference measure. -/
def sumLaw : SigmaValuation X where
  toFun U := μ U + ν U
  map_bot' := by simp
  monotone' _ _ h := add_le_add (μ.mono h) (ν.mono h)
  modular' U V := by
    rw [add_add_add_comm, μ.modular, ν.modular, add_add_add_comm]
  σcontinuous' f hf := by
    rw [μ.σcontinuous hf, ν.σcontinuous hf]
    exact ENNReal.iSup_add_iSup_of_monotone (μ.mono.comp hf) (ν.mono.comp hf)

instance : IsFiniteValuation (sumLaw μ ν) :=
  ⟨ENNReal.add_ne_top.mpr ⟨μ.measure_ne_top _, ν.measure_ne_top _⟩⟩

include fit in
theorem ran_sum : ran (sumLaw μ ν) = ran μ ⊔ ran ν := by
  apply (isFitted_eq_iff fit _ _).mpr
  intro U
  rw [sup_le_iff]
  simp only [ran_le_openSub_iff _ fit]
  change μ U + ν U = μ ⊤ + ν ⊤ ↔ _
  constructor
  · intro e
    have a := μ.le_map_top U
    have b := ν.le_map_top U
    exact ⟨le_antisymm a (le_of_not_gt fun h =>
      (ENNReal.add_lt_add_of_lt_of_le (ν.measure_ne_top _) h b).ne e),
      le_antisymm b (le_of_not_gt fun h =>
      (ENNReal.add_lt_add_of_le_of_lt (μ.measure_ne_top _) a h).ne e)⟩
  · rintro ⟨a, b⟩
    rw [a, b]

include fit in
/-- Ran records absolute continuity on *all* sublocales. The direction
of inclusion matters. A law concentrated on the smaller Ran inherits
every null region of the larger one. -/
theorem ran_le_iff_null :
    ran ν ≤ ran μ ↔ ∀ Z, μ.outerSub Z = 0 → ν.outerSub Z = 0 := by
  constructor
  · intro le Z hz
    have t : (sumLaw μ ν).outerSub Z = 0 := by
      apply (null_iff_no_relative_closed _ fit Z).mpr
      rw [ran_sum μ fit ν, sup_eq_left.mpr le]
      intro U hu
      have a := (null_iff_no_relative_closed μ fit Z).mp hz U hu
      have b := (ran_le_iff_full μ fit ν).mp le U a
      exact congrArg₂ (· + ·) a b
    refine le_zero_iff.mp (le_trans ?_ t.le)
    apply _root_.le_iInf₂
    intro U hu
    exact (ν.outerSub_le_of_le hu).trans (le_add_left le_rfl)
  · intro h
    apply (ran_le_iff_full μ fit ν).mpr
    intro U hu
    have a : μ.outerSub (closedSub U) = 0 := by
      rw [μ.outerSub_closedSub fit, hu, tsub_self]
    have b := h _ a
    rw [ν.outerSub_closedSub fit, tsub_eq_zero_iff_le] at b
    exact le_antisymm (ν.le_map_top _) b

include fit in
theorem null_of_faithful (faith : IsFaithful μ) {Z : SigmaSublocale X}
    (hz : μ.outerSub Z = 0) : ν.outerSub Z = 0 := by
  apply (ran_le_iff_null μ fit ν).mp _ Z hz
  rw [(ran_eq_top_iff μ fit).mpr faith]
  exact le_top

end
end Random
