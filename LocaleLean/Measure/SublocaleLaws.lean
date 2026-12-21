/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Measure.MeasureCongr

/-! # Finite laws from the sublocale lattice

Simpson's outer extension identifies finite σ-valuations on a fitted
base with finite cocontinuous σ-valuations on its sublocale lattice.
The second description requires no distinguished class of opens.
-/

namespace SigmaValuation
open SigmaSublocale SigmaCompleteLattice
variable {X : Type*} [SigmaFrame X]

/-- Restriction to opens uses only the countable joins of opens. -/
noncomputable def onOpens (ν : SigmaValuation (SigmaSublocale X)) : SigmaValuation X where
  toFun U := ν (openSub U)
  map_bot' := by rw [openSub_bot, ν.map_bot]
  monotone' := fun _ _ h => ν.mono (openSub_mono h)
  modular' U V := by rw [openSub_sup, openSub_inf, ν.modular]
  σcontinuous' f hf := by
    rw [openSub_σSup, SigmaSublocale.iSup_eq_sSup]
    exact ν.σcontinuous (f := openSub ∘ f) (fun _ _ h => openSub_mono (hf h))

theorem onOpens_top (ν : SigmaValuation (SigmaSublocale X)) :
    ν.onOpens ⊤ = ν ⊤ := by
  change ν (openSub ⊤) = _
  rw [openSub_top]

/-- A cocontinuous law is determined by its values on open sublocales.
This direction does not require finiteness. -/
theorem outerSub_onOpens (fit : IsFitted X) {ν : SigmaValuation (SigmaSublocale X)}
    (h : ν.IsCocontinuous) (Z : SigmaSublocale X) : ν.onOpens.outerSub Z = ν Z := by
  let S := {W | ∃ U, Z ≤ openSub U ∧ W = openSub U}
  have dir : DirectedOn (· ≥ ·) S := by
    rintro _ ⟨U, hu, rfl⟩ _ ⟨V, hv, rfl⟩
    exact ⟨_, ⟨U ⊓ V, by rw [openSub_inf]; exact le_inf hu hv, openSub_inf U V |>.symm⟩,
      inf_le_left, inf_le_right⟩
  have ne : S.Nonempty := ⟨_, ⟨⊤, by rw [openSub_top]; exact le_top, rfl⟩⟩
  have e : ν Z = ⨅ W ∈ S, ν W :=
    (congrArg ν (isFitted_iff_eq_sInf.mp fit Z)).trans (h S dir ne)
  refine le_antisymm (le_trans ?_ e.ge) (le_iInf₂ fun U hu => ν.mono hu)
  apply le_iInf₂
  rintro _ ⟨U, hu, rfl⟩
  exact ν.onOpens.outerSub_le_of_le hu

/-- Intrinsic description of all finite laws. The equivalence preserves
total mass, so the probability laws are the slice of mass one. -/
noncomputable def finiteLawEquiv (fit : IsFitted X) :
    {μ : SigmaValuation X // μ.IsFiniteValuation} ≃
      {ν : SigmaValuation (SigmaSublocale X) // ν.IsFiniteValuation ∧ ν.IsCocontinuous} where
  toFun μ := by
    letI := μ.property
    refine ⟨μ.val.outerSubValuation fit, ⟨?_⟩, ?_⟩
    · change μ.val.outerSub ⊤ ≠ ⊤
      rw [outerSub_top]
      exact μ.val.measure_ne_top _
    intro S dir ne
    obtain ⟨Z, hz⟩ := ne
    exact μ.val.outerSubValuation_isCocontinuousOnFinite fit S dir ⟨Z, hz⟩
      ⟨Z, hz, (μ.val.outerSub_le_top Z).trans_lt (μ.val.measure_lt_top _)⟩
  invFun ν := ⟨ν.val.onOpens, ⟨by rw [onOpens_top]; exact ν.property.1.measure_top_lt_top⟩⟩
  left_inv μ := by exact Subtype.ext (SigmaValuation.ext (fun U => μ.val.outerSub_openSub U))
  right_inv ν := by exact Subtype.ext (SigmaValuation.ext (outerSub_onOpens fit ν.property.2))

end SigmaValuation
