/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/

import LocaleLean.Integration.IndicatorReports
import LocaleLean.Integration.ReflectSublocales
import LocaleLean.Integration.BoundedPrice

/-! # Finite and countable decisions about old opens

On a faithful fitted space, deciding finitely many old tests preserves
the order of all old sublocales. Deciding a suitable decreasing sequence
of old tests removes exactly the prescribed null exception in the sense
of the existence criterion below. Other null parts can disappear too.
-/

open scoped LocaleIntegral
namespace LocaleLean.Integration.Conditioning
open SigmaValuation Reals
open SigmaSublocale (IsFitted ReflectsSublocales pullback openSub)
noncomputable section
universe u v
variable {X : Type u} [SigmaFrame X] (μ : SigmaValuation X) [IsFiniteValuation μ]
  (fit : IsFitted X) {ι : Type v}

/-- A new report has old representatives on both sides of a single decision. -/
theorem widen_parts (E : ι → X) (T : Set ι) (i : ι) :
    let w := widen μ fit E (Set.subset_insert i T)
    let u := base fit (requests μ E T) (E i)
    (∀ A, ∃ U, w U = A ⊓ w u) ∧ (∀ A, ∃ U, w U = A ⊔ w u) := by
  let s := requests μ E T
  let t := requests μ E (insert i T)
  obtain ⟨V, hc⟩ := complemented μ fit (E i)
  let S : Clopen (Hull μ fit) := ⟨_, V, hc⟩
  have add (j) : (∃ k, t j = s k) ∨ price fit (t j) = S.χ := by
    rcases j with ⟨j, hj⟩
    rcases Set.mem_insert_iff.mp hj with rfl | h
    · exact Or.inr (Version.unique fit (faithful μ fit) (price_spec fit _)
        (event_version _ _ _ hc))
    · exact Or.inl ⟨⟨_, h⟩, rfl⟩
  constructor
  · intro A
    obtain ⟨B, e⟩ := report_on_side fit s t S add (.inl rfl) A
    refine ⟨B ⊓ base fit s (E i), incl_injective fit t e.symm⟩
  · intro A
    obtain ⟨B, e⟩ := report_on_side fit s t S add (.inr rfl) A
    refine ⟨B ⊔ base fit s (E i), incl_injective fit t ?_⟩
    change incl fit s B ⊔ S.elt = incl fit t A ⊔ S.elt
    have a := congrArg (fun H => H ⊔ S.elt) e.symm
    simpa only [sup_inf_right, S.isCompl'.symm.sup_eq_top, inf_top_eq] using a

/-- One more decision about an original open preserves all previous
sublocale distinctions, whether or not the starting law was faithful. -/
theorem widen_reflects (E : ι → X) (T : Set ι) (i : ι) :
    ReflectsSublocales (widen μ fit E (Set.subset_insert i T)) := by
  have inj : Function.Injective (widen μ fit E (Set.subset_insert i T)) :=
    fun _ _ h => incl_injective fit _ (congrArg (incl fit (requests μ E (insert i T))) h)
  exact ReflectsSublocales.of_split inj (base fit (requests μ E T) (E i))
    (widen_parts μ fit E T i).1 (widen_parts μ fit E T i).2

/-- No finite list of decisions about old opens can eliminate even one
nonempty sublocale on a faithful base. -/
theorem finite_reflects (faith : Random.IsFaithful μ) (E : ι → X)
    {T : Set ι} (fin : T.Finite) :
    ReflectsSublocales (base fit (requests μ E T)) := by
  induction T, fin using Set.Finite.induction_on with
  | empty =>
    apply ReflectsSublocales.of_bijective
    refine ⟨base_injective fit _ faith, fun A => ?_⟩
    obtain ⟨U, h⟩ := off_requests fit (μ := μ) (E := E) (S := ∅) (D := ⊤)
      (by simp) A.property
    rw [SigmaFrameHom.map_top, inf_top_eq] at h
    exact ⟨U, incl_injective fit _ h.symm⟩
  | @insert i T _ _ ih => exact (widen_reflects μ fit E T i).comp ih

/-- Countably many yes-or-no decisions suffice exactly for nullity.
They can be nested and their prices given an explicit upper bound. -/
theorem null_iff_countable_decisions (Z : SigmaSublocale X) :
    μ.outerSub Z = 0 ↔ ∃ E : ℕ → X, Antitone E ∧
      (∀ n, Z ≤ openSub (E n) ∧ (μ (E n)).toReal < 1 / (n + 1 : ℝ)) ∧
      pullback (base fit (requests μ E Set.univ)) Z = ⊥ := by
  constructor
  · intro hz
    have meet (A B) (a : Z ≤ openSub A) (b : Z ≤ openSub B) : Z ≤ openSub (A ⊓ B) := by
      rw [SigmaSublocale.openSub_inf]
      exact le_inf a b
    obtain ⟨E, anti, h⟩ := decreasing_exceptions μ meet (null_neighborhood hz)
    let s := requests μ E Set.univ
    obtain ⟨W, cover, c⟩ := cover_complements (law_faithful fit s) _ (law_base fit s)
      (U := E) (fun i => (h i).1) (fun i => request_decided μ fit (Set.mem_univ i))
    exact ⟨E, anti, fun i => (h i).symm, pullback_eq_bot_of_cover _ (U := E) cover
      (fun i => (h i).2) (fun i => (c i).inf_eq_bot)⟩
  · rintro ⟨E, _, _, h⟩
    let s := requests μ E Set.univ
    rw [← outer_pullback fit (fitted fit s) _ (law_base fit s), h,
      SigmaValuation.outerSub_bot]

end
end LocaleLean.Integration.Conditioning
