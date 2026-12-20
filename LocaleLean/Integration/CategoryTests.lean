/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.CategoryPatches
import LocaleLean.Integration.CountableQuestions
import LocaleLean.Integration.ErgodicRecognition
import LocaleLean.Integration.ClearHitTests
import LocaleLean.Integration.MeasuredSelection

/-! # Automatic observability below the category covering number

At each test it suffices to attend to its own countable algebra with
predecessors. The full invariant algebra can be of arbitrary size.
-/

open Cardinal Order Observable SigmaValuation SigmaCompleteLattice LocaleLean.Integration
open SigmaSublocale
noncomputable section
namespace Order.TestAlgebra
variable {X : Type*} [SigmaFrame X] {μ : SigmaValuation X} [IsFiniteValuation μ]
  {S : Set (SigmaSublocale X)} (h : TestAlgebra S)
  {ι : Type} {b : ι → X} (size : #ι < CategoryCover.number)
  (base : SigmaFrame.IsSigmaBasis b)
local notation "L" => SigmaSublocale X
local notation "B" => Clopen (SigmaSublocale X)

theorem countable_subalgebra (ct : S.Countable) : Countable h.subalgebra := by
  let := ct.to_subtype
  let f : h.subalgebra → S := fun a => ⟨a.val.elt,a.property⟩
  exact Function.Injective.countable (f := f) fun _ _ e =>
    Subtype.ext (Clopen.ext (congrArg Subtype.val e))

variable (fit : IsFitted X) (faith : Random.IsFaithful μ)
include h fit faith size base

theorem category_patch (ct : S.Countable) {u : X} (n : u ≠ ⊥) :
    ∃ v, v ≤ u ∧ v ≠ ⊥ ∧ OnOpen (Subtype.val : S → L) v := by
  let pr := faith.principalIdeals
  let ρ := μ.outerSubValuation fit
  let : IsFiniteValuation ρ := ⟨μ.outerSub_top.trans_ne (μ.measure_ne_top _)⟩
  have z : Clopen.ofOpenSub u ≠ ⊥ := fun e => n (openSub_injective
    ((congrArg Clopen.elt e).trans openSub_bot.symm))
  let w := fun i => Clopen.ofOpenSub (b i)
  have a : ∀ v ∈ (openTopology pr).opens, ∀ t ∈ (openTopology pr).opens,
      (∀ i, w i ≤ v → w i ≤ t) → v ≤ t := by
    rintro _ ⟨v,rfl⟩ _ ⟨t,rfl⟩ j
    exact openSub_mono (base.order _ _ fun i l => openSub_le_openSub_iff.mp (j i (openSub_mono l)))
  obtain ⟨_,⟨v,rfl⟩,l,d,k⟩ := (openTopology pr).category_patch (charge_strict fit faith)
    (limits_opens ρ pr) (h.limits ρ) (h.countable_subalgebra ct) (w := w)
    size (fun _ => Set.mem_range_self _) a (Set.mem_range_self _) z
  refine ⟨v,openSub_le_openSub_iff.mp l,?_,fun y => ?_⟩
  · rintro rfl
    exact d (Clopen.ext openSub_bot)
  obtain ⟨c,_,r⟩ := h.compl _ y.property
  obtain ⟨x,e⟩ := k (⟨_,c,r⟩ : B) y.property
  exact ⟨x,congrArg Clopen.elt e⟩

theorem observable_below_cover {f : X →σ X} (erg : OpenErgodic f)
    (p : HasPredecessors (pullback f) S) : S ⊆ Set.range openSub := by
  intro x m
  obtain ⟨T,_,ct,k,l,a⟩ := h.countable_family p (fun _ => ⟨x,m⟩)
  exact observable_of_patch faith.principalIdeals (k.category_patch size base fit faith ct)
    erg l (a 0)

end Order.TestAlgebra
end
