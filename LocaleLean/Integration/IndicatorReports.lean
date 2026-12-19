/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/

import LocaleLean.Integration.SelectiveConditioning

/-! # Reports after revealing one more indicator

On either side of the new decision every new report agrees with an
old one. This works for any Boolean event in the measured hull.
-/

open scoped LocaleIntegral
namespace LocaleLean.Integration.Conditioning
open SigmaValuation Reals SigmaCompleteLattice
open SigmaSublocale (IsFitted)
noncomputable section
universe u v w
variable {X Y : Type u} [SigmaFrame X] [SigmaFrame Y]
  {μ : SigmaValuation X} [IsFiniteValuation μ]
  {ι : Type v} {κ : Type w} (fit : IsFitted X) (s : ι → L¹ₗ μ)

theorem char_slice (b : X →σ Y) (S : Clopen Y) {D : Y} (side : D = S.elt ∨ D = S.compl)
    (W : Reals) : ∃ U, S.χ W ⊓ D = b U ⊓ D := by
  let q := SigmaSublocale.Quotient.mkHom (SigmaSublocale.openSub D)
  have r : ∃ f : C X, C.pullback q S.χ = C.pullback q (C.pullback b f) := by
    rw [Clopen.pullback_char]
    rcases side with e | e
    · have h : S.map q = ⊤ := by
        apply Clopen.ext
        change q S.elt = ⊤
        rw [← q.map_top]
        apply SigmaSublocale.Quotient.mk_eq_mk.mpr
        change S.elt ⊓ D = ⊤ ⊓ D
        rw [e, inf_idem, top_inf_eq]
      exact ⟨1, by rw [h, Clopen.χ_top, show C.pullback b 1 = 1 from C.pullback_ofReal b 1,
        show C.pullback q 1 = 1 from C.pullback_ofReal q 1]⟩
    · have h : S.map q = ⊥ := by
        apply Clopen.ext
        change q S.elt = ⊥
        rw [← q.map_bot]
        apply SigmaSublocale.Quotient.mk_eq_mk.mpr
        change S.elt ⊓ D = ⊥ ⊓ D
        rw [e, S.isCompl'.inf_eq_bot, bot_inf_eq]
      exact ⟨0, by rw [h, Clopen.χ_bot, show C.pullback b 0 = 0 from C.pullback_ofReal b 0,
        show C.pullback q 0 = 0 from C.pullback_ofReal q 0]⟩
  obtain ⟨f, e⟩ := r
  exact ⟨f W, SigmaSublocale.Quotient.mk_eq_mk.mp
    (show q (S.χ W) = q (b (f W)) from DFunLike.congr_fun e W)⟩

/-- Adding one indicator to a family gives two pieces of old reports. -/
theorem report_on_side (t : κ → L¹ₗ μ) (S : Clopen (Hull μ fit))
    (added : ∀ i, (∃ j, t i = s j) ∨ price fit (t i) = S.χ)
    {D : Hull μ fit} (side : D = S.elt ∨ D = S.compl) (A : Space fit t) :
    ∃ B : Space fit s, incl fit t A ⊓ D = incl fit s B ⊓ D := by
  suffices aux : ∀ a, Test fit t a → ∃ b, Test fit s b ∧ a ⊓ D = b ⊓ D by
    obtain ⟨b, hb, e⟩ := aux _ A.property
    exact ⟨⟨_, hb⟩, e⟩
  intro a h
  induction h with
  | old U => exact ⟨_, .old U, rfl⟩
  | read i W =>
    rcases added i with ⟨j, e⟩ | e
    · exact ⟨_, .read j W, by rw [e]⟩
    obtain ⟨U, eq⟩ := char_slice (embed μ fit) S side W
    exact ⟨_, .old U, by rw [e, eq]⟩
  | @meet a b _ _ x y =>
    obtain ⟨U, hu, e⟩ := x
    obtain ⟨V, hv, d⟩ := y
    exact ⟨_, .meet hu hv, by rw [inf_inf_distrib_right a b, e, d, ← inf_inf_distrib_right]⟩
  | union _ _ x y =>
    obtain ⟨U, hu, e⟩ := x
    obtain ⟨V, hv, d⟩ := y
    exact ⟨_, .union hu hv, by rw [inf_sup_right, e, d, ← inf_sup_right]⟩
  | join f _ ih =>
    choose U hu eq using ih
    exact ⟨_, .join U hu, by rw [SigmaFrame.σSup_inf_eq, funext eq, ← SigmaFrame.σSup_inf_eq]⟩

/-- Revealing a bit that splits every old report preserves the
density of each old dense open. -/
theorem dense_after_bit (t : κ → L¹ₗ μ) (S : Clopen (Hull μ fit))
    (added : ∀ i, (∃ j, t i = s j) ∨ price fit (t i) = S.χ)
    (split : ∀ A : Space fit s, A ≠ ⊥ →
      incl fit s A ⊓ S.elt ≠ ⊥ ∧ incl fit s A ⊓ S.compl ≠ ⊥)
    {U : X} (hit : ∀ B : Space fit s, B ≠ ⊥ → B ⊓ base fit s U ≠ ⊥)
    (A : Space fit t) (ne : A ≠ ⊥) : A ⊓ base fit t U ≠ ⊥ := by
  intro e
  have z : incl fit t A ⊓ embed μ fit U = ⊥ := (congrArg (incl fit t) e).trans
    (incl fit t).map_bot
  have empty (D : Hull μ fit) (side : D = S.elt ∨ D = S.compl) :
      incl fit t A ⊓ D = ⊥ := by
    obtain ⟨B, eq⟩ := report_on_side fit s t S added side A
    by_cases h : B = ⊥
    · rw [eq, h, SigmaFrameHom.map_bot, bot_inf_eq]
    have a : incl fit s (B ⊓ base fit s U) ⊓ D ≠ ⊥ := by
      rcases side with rfl | rfl
      · exact (split _ (hit _ h)).1
      · exact (split _ (hit _ h)).2
    apply False.elim
    apply a
    change incl fit s B ⊓ embed μ fit U ⊓ D = ⊥
    rw [inf_right_comm, ← eq, inf_right_comm, z, bot_inf_eq]
  apply ne
  apply incl_injective fit t
  have a := congrArg (fun V => incl fit t A ⊓ V) S.isCompl'.sup_eq_top
  rw [inf_sup_left, empty _ (.inl rfl), empty _ (.inr rfl), bot_sup_eq, inf_top_eq] at a
  exact a.symm.trans (incl fit t).map_bot.symm

end
end LocaleLean.Integration.Conditioning
