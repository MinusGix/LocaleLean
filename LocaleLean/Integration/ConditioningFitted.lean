/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.ContinuousConditioning
import LocaleLean.Integration.ClopenSeries
import LocaleLean.Regularity

/-! # Fittedness of the generated refinement

Closed sublocales of the generators are meets of open neighbourhoods.
For real tests we use only interpolation and the two rational rays.
-/

open scoped LocaleIntegral
namespace LocaleLean.Integration.Conditioning
open SigmaValuation SigmaCompleteLattice Reals SigmaSublocale
noncomputable section
universe u v
variable {X Y : Type*} [SigmaFrame X] [SigmaFrame Y]

private def FittedAt (U : X) : Prop :=
  ∀ Z : SigmaSublocale X, (∀ V, closedSub U ≤ openSub V → Z ≤ openSub V) → Z ≤ closedSub U

private theorem fitted_of_all (h : ∀ U : X, FittedAt U) : IsFitted X := by
  apply isFitted_of_closedSub_eq_sInf
  intro U
  apply le_antisymm
  · apply SigmaSublocale.le_sInf
    rintro _ ⟨_, hu, rfl⟩
    exact hu
  exact h U _ (fun V hv => SigmaSublocale.sInf_le ⟨V, hv, rfl⟩)

private theorem FittedAt.with_sup {U : X} (h : FittedAt U) (D Z : SigmaSublocale X)
    (hz : ∀ V, closedSub U ≤ openSub V → Z ≤ D ⊔ openSub V) : Z ≤ D ⊔ closedSub U := by
  let S := {W : SigmaSublocale X | ∃ V, closedSub U ≤ openSub V ∧ W = openSub V}
  have le : InfSet.sInf S ≤ closedSub U :=
    h _ fun V hv => SigmaSublocale.sInf_le ⟨V, hv, rfl⟩
  refine le_trans ?_ (sup_le_sup_left le D)
  rw [SigmaSublocale.sup_sInf]
  apply SigmaSublocale.le_sInf
  rintro _ ⟨_, ⟨V, hv, rfl⟩, rfl⟩
  exact hz V hv

private theorem FittedAt.meet {a b : X} (ha : FittedAt a) (hb : FittedAt b) :
    FittedAt (a ⊓ b) := by
  intro Z h
  rw [closedSub_inf] at *
  apply hb.with_sup
  intro V hv
  rw [sup_comm]
  apply ha.with_sup
  intro U hu
  rw [← openSub_sup]
  exact h _ (by rw [openSub_sup]; exact sup_le_sup hu hv |>.trans (sup_comm _ _).le)

private theorem FittedAt.union {a b : X} (ha : FittedAt a) (hb : FittedAt b) :
    FittedAt (a ⊔ b) := by
  intro Z h
  rw [closedSub_sup] at *
  exact le_inf (ha Z fun V hv => h V (inf_le_left.trans hv))
    (hb Z fun V hv => h V (inf_le_right.trans hv))

private theorem fitted_join (f : ℕ → X) (hf : ∀ i, FittedAt (f i)) : FittedAt (σSup f) :=
  fun Z h => le_closedSub_σSup f Z fun i => hf i Z fun V hv =>
    h V ((closedSub_σSup_le f i).trans hv)

private theorem inside_le {Z : SigmaSublocale X} {U V : X}
    (h : ∀ W, closedSub U ≤ openSub W → Z ≤ openSub W)
    (i : WellInside V U) : Z ≤ closedSub V := by
  obtain ⟨C, hd, ht⟩ := i
  exact (h C (closedSub_le_openSub_iff.mpr ((sup_comm _ _).trans ht))).trans
    (fun _ _ => closedSub_rel_implies_openSub_rel hd)

theorem fitted_of_clopens (hc : ClopenGenerated X) : IsFitted X := by
  apply fitted_of_all
  intro U
  obtain ⟨C, rfl⟩ := hc U
  apply fitted_join
  intro n Z h
  exact inside_le h ⟨_, (C n).isCompl'.inf_eq_bot, (C n).isCompl'.sup_eq_top⟩

private theorem closed_indexed {ι : Type*} [Encodable ι] (f : ι → X) (Z : SigmaSublocale X)
    (h : ∀ i, Z ≤ closedSub (f i)) : Z ≤ closedSub (σiSup f) := by
  apply le_closedSub_σSup
  intro n
  split
  · exact h _
  · simp

private theorem interval_inside {p q r t : ℚ} (hp : p < r) (hq : t < q) :
    WellInside (gen r t) (gen p q) := by
  refine ⟨lowerRay r ⊔ upperRay t, ?_, ?_⟩
  · rw [gen_eq_upperRay_inf_lowerRay, inf_sup_left, inf_right_comm,
      upperRay_inf_lowerRay_of_le le_rfl, bot_inf_eq, bot_sup_eq, inf_assoc,
      inf_comm (lowerRay t), upperRay_inf_lowerRay_of_le le_rfl, inf_bot_eq]
  · rw [gen_eq_upperRay_inf_lowerRay, sup_inf_right]
    have a := upperRay_sup_lowerRay_of_lt hp
    have b := upperRay_sup_lowerRay_of_lt hq
    rw [sup_comm (lowerRay q), sup_assoc (lowerRay r), b, sup_top_eq,
      ← sup_assoc, a, top_sup_eq, inf_top_eq]

theorem fitted_reals : IsFitted Reals := by
  classical
  apply fitted_of_all
  intro U Z hz
  rw [eq_σiSup_gen_le U]
  apply closed_indexed
  intro b
  split
  next hb =>
    have h : ∀ V, closedSub (gen b.1 b.2) ≤ openSub V → Z ≤ openSub V :=
      fun V hv => hz V ((closedSub_anti hb).trans hv)
    rw [gen_eq_σiSup_interp]
    apply closed_indexed
    intro d
    split
    next hd => exact inside_le h (interval_inside hd.1 hd.2.2)
    · simp
  · simp

private theorem fitted_image (fit : IsFitted X) (h : X →σ Y) (U : X) : FittedAt (h U) := by
  intro Z hz
  rw [← pullback_closed, pullback_eq_sInf_openSub_of_fitted fit]
  apply SigmaSublocale.le_sInf
  rintro _ ⟨V, hv, rfl⟩
  apply hz
  rw [← pullback_closed, ← pullback_openSub]
  exact pullback_mono h hv

/-- Fittedness descends to any σ-frame quotient, including Ran. -/
theorem fitted_quotient (fit : IsFitted X) (D : SigmaSublocale X) : IsFitted D.Quotient := by
  apply fitted_of_all
  intro A
  induction A using SigmaSublocale.Quotient.inductionOn with
  | _ U => exact fitted_image fit (SigmaSublocale.Quotient.mkHom D) U

variable {μ : SigmaValuation X} [IsFiniteValuation μ]
  {ι : Type v} (fit : IsFitted X) (s : ι → L¹ₗ μ)

theorem fitted : IsFitted (Space fit s) := by
  apply fitted_of_all
  rintro ⟨a, ha⟩
  induction ha with
  | old U => exact fitted_image fit (base fit s) U
  | read i W => exact fitted_image fitted_reals (readout fit s i) W
  | meet _ _ a b => exact a.meet b
  | union _ _ a b => exact a.union b
  | join f hf ih => exact fitted_join (X := Space fit s) (fun n => ⟨f n, hf n⟩) ih

end
end LocaleLean.Integration.Conditioning
