/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Measure.SublocaleLaws
import LocaleLean.PullbackSublocale
import LocaleLean.Random

/-! # Changing the presentation of a measured sublocale lattice

An order isomorphism of the sublocale lattices of fitted σ-frames transports
finite laws, all outer masses, the random sublocale, and faithfulness.
No preservation of the original opens is required.
-/

open SigmaCompleteLattice

theorem OrderIso.map_σSup {A B : Type*} [SigmaCompleteLattice A] [SigmaCompleteLattice B]
    (e : A ≃o B) (f : ℕ → A) : e (σSup f) = σSup (e ∘ f) :=
  le_antisymm (e.le_symm_apply.mp (σSup_le _ _ fun i => e.le_symm_apply.mpr (le_σSup (e ∘ f) i)))
    (σSup_le _ _ fun i => e.monotone (le_σSup f i))

namespace OrderIso
open SigmaSublocale
variable {X Y : Type*} [SigmaFrame X] [SigmaFrame Y] (e : X ≃o Y)

/-- Order isomorphisms between σ-frames preserve their operations. -/
def toSigmaFrameHom : X →σ Y where
  toFun := e
  map_top' := e.map_top
  map_bot' := e.map_bot
  map_inf' := e.map_inf
  map_σSup' := e.map_σSup

/-- Relabel all sublocales by a change of observable coordinates. -/
def sublocales : SigmaSublocale X ≃o SigmaSublocale Y where
  toFun := directImage e.symm.toSigmaFrameHom
  invFun := directImage e.toSigmaFrameHom
  left_inv A := by
    apply SigmaSublocale.ext
    intro a b
    change A.rel (e.symm (e a)) (e.symm (e b)) ↔ _
    rw [e.symm_apply_apply, e.symm_apply_apply]
  right_inv B := by
    apply SigmaSublocale.ext
    intro a b
    change B.rel (e (e.symm a)) (e (e.symm b)) ↔ _
    rw [e.apply_symm_apply, e.apply_symm_apply]
  map_rel_iff' := by
    intro A B
    constructor
    · intro h a b hab
      have k : B.rel (e.symm (e a)) (e.symm (e b)) := by
        rwa [e.symm_apply_apply, e.symm_apply_apply]
      have out : A.rel (e.symm (e a)) (e.symm (e b)) := h (e a) (e b) k
      rwa [e.symm_apply_apply, e.symm_apply_apply] at out
    exact fun h => (gc_directImage_pullback e.symm.toSigmaFrameHom).monotone_l h

@[simp] theorem sublocales_open (u : X) : e.sublocales (openSub u) = openSub (e u) := by
  apply SigmaSublocale.ext
  intro a b
  change e.symm a ⊓ u = e.symm b ⊓ u ↔ a ⊓ e u = b ⊓ e u
  rw [← e.apply_eq_iff_eq, e.map_inf, e.map_inf, e.apply_symm_apply, e.apply_symm_apply]

end OrderIso

namespace SigmaValuation
noncomputable section

section
variable {L M : Type*} [CompleteLattice L] [CompleteLattice M]
  (ρ : SigmaValuation M) (e : L ≃o M)

def reindex : SigmaValuation L where
  toFun A := ρ (e A)
  map_bot' := by rw [e.map_bot, ρ.map_bot]
  monotone' := ρ.mono.comp e.monotone
  modular' A B := by rw [e.map_sup, e.map_inf, ρ.modular]
  σcontinuous' f hf := by rw [e.map_σSup, ρ.σcontinuous (e.monotone.comp hf)]; rfl

theorem IsCocontinuous.reindex {ρ : SigmaValuation M} (h : ρ.IsCocontinuous) :
    (ρ.reindex e).IsCocontinuous := by
  intro C dir ne
  have f : DirectedOn (· ≥ ·) (e '' C) := dir.mono_comp (fun _ _ le => e.monotone le)
  have hc := h _ f (ne.image e)
  unfold IsCocontinuousOn at hc
  rw [sInf_image, iInf_image] at hc
  change ρ (e (sInf C)) = _
  rw [e.map_sInf]
  exact hc

end

open SigmaSublocale Random
variable {X Y : Type*} [SigmaFrame X] [SigmaFrame Y]
  (μ : SigmaValuation X) (fit : IsFitted X)
  (e : SigmaSublocale Y ≃o SigmaSublocale X)

/-- The law on any alternative presentation. -/
def along : SigmaValuation Y := ((μ.outerSubValuation fit).reindex e).onOpens

theorem along_apply (u : Y) : μ.along fit e u = μ.outerSub (e (openSub u)) := rfl

@[simp] theorem along_top : μ.along fit e ⊤ = μ ⊤ := by
  rw [along_apply, openSub_top, e.map_top, μ.outerSub_top]

instance along_probability [μ.IsProbabilityValuation] : (μ.along fit e).IsProbabilityValuation :=
  ⟨(μ.along_top fit e).trans IsProbabilityValuation.measure_top⟩

variable [IsFiniteValuation μ]

instance along_finite : (μ.along fit e).IsFiniteValuation :=
  ⟨(μ.along_top fit e).trans_ne (μ.measure_ne_top _)⟩

theorem along_outer (fy : IsFitted Y) (A : SigmaSublocale Y) :
    (μ.along fit e).outerSub A = μ.outerSub (e A) :=
  outerSub_onOpens fy (IsCocontinuous.reindex e
    ((finiteLawEquiv fit ⟨μ, inferInstance⟩).property.2 :
      (μ.outerSubValuation fit).IsCocontinuous)) A

theorem along_ran (fy : IsFitted Y) : e (ran (μ.along fit e)) = ran μ := by
  refine le_antisymm (e.le_symm_apply.mp ?_) ?_
  · exact _root_.sInf_le (show e.symm (ran μ) ∈ fullMeasureSet (μ.along fit e) by
      change (μ.along fit e).outerSub _ = _
      rw [along_outer μ fit e fy, e.apply_symm_apply, along_top, ran_measure μ fit])
  exact _root_.sInf_le (show e (ran (μ.along fit e)) ∈ fullMeasureSet μ by
    change μ.outerSub _ = μ ⊤
    rw [← along_outer μ fit e fy, ran_measure _ fy, along_top])

theorem along_faithful_iff (fy : IsFitted Y) :
    IsFaithful (μ.along fit e) ↔ IsFaithful μ := by
  rw [← ran_eq_top_iff _ fy, ← ran_eq_top_iff _ fit, ← e.apply_eq_iff_eq,
    e.map_top, along_ran μ fit e fy]

include fit in
/-- For finite laws, agreement on observables already gives agreement
on every region, even when observables change. -/
theorem outer_agree_iff (fy : IsFitted Y) (ν : SigmaValuation Y) :
    (∀ A, μ.outerSub (e A) = ν.outerSub A) ↔ ∀ u, μ.outerSub (e (openSub u)) = ν u := by
  refine ⟨fun h u => (h _).trans (ν.outerSub_openSub u), fun h A => ?_⟩
  rw [← along_outer μ fit e fy, show μ.along fit e = ν from SigmaValuation.ext h]

end
end SigmaValuation
