/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.SigmaSublocale.CoframeMaps
import LocaleLean.Measure.LawTransport
import LocaleLean.Integration.NullStructure
import LocaleLean.Integration.IntrinsicGDelta

/-! # Transport of laws by coframe maps

No bijectivity or open preservation is needed. A coframe map still
preserves the local countable joins of opens. On fitted bases this
suffices to transport all finite prices and exact exceptions.
-/

open SigmaSublocale SigmaCompleteLattice
open scoped ENNReal
namespace Order.IsCoframeMap
noncomputable section

variable {X Y : Type*} [SigmaFrame X] [SigmaFrame Y]
  {F : SigmaSublocale X → SigmaSublocale Y} (h : IsCoframeMap F)
  (ν : SigmaValuation Y) (fit : IsFitted X) (fy : IsFitted Y)

/-- The direct image, left adjoint to F. -/
def image (h : IsCoframeMap F) := (Observable.laws_of_coframe h).region

include h in
theorem envelope (fit : IsFitted X) :
    Observable.LocalLaws.envelope (F ∘ openSub) = F :=
  Observable.coframe_ext ((Observable.laws_of_coframe h).coframe fit) h
    ((Observable.laws_of_coframe h).on_open fit)

theorem adjoint (fit : IsFitted X) : GaloisConnection h.image F :=
  by
    have t := (Observable.laws_of_coframe h).adjunction fit
    rw [h.envelope fit] at t
    exact t

theorem image_eq_bot (Z : SigmaSublocale Y) : h.image Z = ⊥ ↔ Z = ⊥ :=
  (Observable.laws_of_coframe h).region_eq_bot Z

include h in
theorem open_join (f : ℕ → X) :
    F (openSub (σSup f)) = ⨆ i, F (openSub (f i)) := by
  simpa only [Function.comp_apply,top_inf_eq] using (Observable.laws_of_coframe h).join ⊤ f

include h fy in
theorem map_gdelta {Z : SigmaSublocale X} (g : IsGDelta Z) : IsGDelta (F Z) := by
  obtain ⟨u,rfl⟩ := g
  rw [SigmaSublocale.iInf_eq_sInf]
  change IsGDelta (F (⨅ i, openSub (u i)))
  rw [h.map_iInf]
  apply (gdelta_iff_dual_lindelof fy _).mpr
  exact Frame.IsLindelofElem.σSup (fun i => OrderDual.toDual (F (openSub (u i))))
    fun i => (gdelta_of_complemented fy
      ⟨_,h.isCompl (openSub_isCompl_closedSub (u i))⟩).dual_lindelof

/-- The transported law reads prices of the images of the open tests. -/
def law (h : IsCoframeMap F) (ν : SigmaValuation Y) (fy : IsFitted Y) : SigmaValuation X where
  toFun u := ν.outerSub (F (openSub u))
  map_bot' := by rw [openSub_bot,h.map_bot,ν.outerSub_bot]
  monotone' _ _ le := ν.outerSub_mono (h.mono (openSub_mono le))
  modular' u v := by
    rw [openSub_sup,openSub_inf,h.map_sup,h.map_inf,ν.outerSub_modular fy]
  σcontinuous' f m := by
    rw [h.open_join]
    exact (ν.outerSubValuation fy).σcontinuous (f := fun i => F (openSub (f i)))
      (fun _ _ le => h.mono (openSub_mono (m le)))

theorem law_apply (u : X) : h.law ν fy u = ν.outerSub (F (openSub u)) := rfl

theorem law_top : h.law ν fy ⊤ = ν ⊤ := by
  rw [h.law_apply,openSub_top,h.map_top,ν.outerSub_top]

instance [ν.IsFiniteValuation] : (h.law ν fy).IsFiniteValuation :=
  ⟨(h.law_top ν fy).trans_ne (ν.measure_ne_top _)⟩

instance [ν.IsProbabilityValuation] : (h.law ν fy).IsProbabilityValuation :=
  ⟨(h.law_top ν fy).trans SigmaValuation.IsProbabilityValuation.measure_top⟩

theorem outer_le (Z : SigmaSublocale X) :
    ν.outerSub (F Z) ≤ (h.law ν fy).outerSub Z :=
  _root_.le_iInf₂ fun _ le => ν.outerSub_mono (h.mono le)

include fit in
/-- Equality holds whenever there is one finite-price test above Z. -/
theorem outer_of_finite {Z : SigmaSublocale X} {u : X} (sub : Z ≤ openSub u)
    (cost : h.law ν fy u ≠ ⊤) :
    ν.outerSub (F Z) = (h.law ν fy).outerSub Z := by
  let S := {W | ∃ v, Z ≤ openSub v ∧ W = F (openSub v)}
  have dir : DirectedOn (· ≥ ·) S := by
    rintro _ ⟨a,ha,rfl⟩ _ ⟨b,hb,rfl⟩
    exact ⟨_,⟨a ⊓ b,by rw [openSub_inf]; exact le_inf ha hb,rfl⟩,
      h.mono (openSub_mono inf_le_left),h.mono (openSub_mono inf_le_right)⟩
  have mem : F (openSub u) ∈ S := ⟨u,sub,rfl⟩
  have eq : F Z = InfSet.sInf S := by
    rw [← h.envelope fit]
    unfold Observable.LocalLaws.envelope
    apply congrArg
    ext
    exact ⟨fun ⟨v,a,b⟩ => ⟨v,a,b.symm⟩,fun ⟨v,a,b⟩ => ⟨v,a,b.symm⟩⟩
  refine le_antisymm (h.outer_le ν fy Z) ?_
  rw [eq]
  have e := ν.outerSubValuation_isCocontinuousOnFinite fy S dir ⟨_,mem⟩
    ⟨_,mem,lt_top_iff_ne_top.mpr cost⟩
  apply le_trans _ e.ge
  apply _root_.le_iInf₂
  rintro _ ⟨a,ha,rfl⟩
  exact (h.law ν fy).outerSub_le_of_le ha

variable [ν.IsFiniteValuation]

include fit in
theorem outer (Z : SigmaSublocale X) : ν.outerSub (F Z) = (h.law ν fy).outerSub Z :=
  h.outer_of_finite ν fit fy (by rw [openSub_top]; exact le_top) ((h.law ν fy).measure_ne_top ⊤)

include h fit fy in
theorem null {μ : SigmaValuation X} [μ.IsFiniteValuation] (faith : Random.IsFaithful μ)
    {Z : SigmaSublocale X} (z : μ.outerSub Z = 0) : ν.outerSub (F Z) = 0 :=
  bot_unique ((h.outer_le ν fy _).trans (Random.null_of_faithful μ fit _ faith z).le)

include fit in
/-- The direct image takes the core to the core of the transported law. -/
theorem image_ran : h.image (Random.ran ν) = Random.ran (h.law ν fy) := by
  apply (isFitted_eq_iff fit _ _).mpr
  intro u
  rw [h.adjoint fit,Random.ran_le_openSub_iff (h.law ν fy) fit,h.law_apply,h.law_top]
  exact ⟨fun le => le_antisymm (ν.outerSub_le_top _)
    ((Random.ran_measure ν fy).ge.trans (ν.outerSub_mono le)),fun eq =>
    _root_.sInf_le (show F (openSub u) ∈ Random.fullMeasureSet ν from eq)⟩

end
end Order.IsCoframeMap
