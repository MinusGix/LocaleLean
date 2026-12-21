/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.ErgodicRecognition

/-! # Equivariant coframe maps are observable

For a countably based fitted domain with a faithful finite law,
ergodicity forces global observability for equivariant maps to
regular systems with surjective action on observables.
-/

open LocaleLean.Integration Order SigmaValuation SigmaCompleteLattice
noncomputable section
namespace SigmaSublocale
variable {X Y : Type*} [SigmaFrame X] [SigmaFrame Y]
local notation "L" => SigmaSublocale X
local notation "B" => Clopen (SigmaSublocale X)
variable {μ : SigmaValuation X} [IsFiniteValuation μ] {F : SigmaSublocale Y → SigmaSublocale X}
  {a : X →σ X} {b : Y →σ Y}

theorem pullback_commutes_iff (f : Y →σ X) :
    (∀ D, pullback a (pullback f D) = pullback f (pullback b D)) ↔ a.comp f = f.comp b := by
  constructor
  · intro h
    exact pullback_injective (funext fun D => by rw [pullback_comp,h,pullback_comp])
  intro h D
  rw [← pullback_comp,h,pullback_comp]

theorem equivariant_pullback (fit : IsFitted X) (faith : Random.IsFaithful μ)
    (basis : SigmaFrame.HasCountableBasis X) [IsRegularσFrame Y]
    (erg : Observable.OpenErgodic a) (onto : Function.Surjective b)
    (h : IsCoframeMap F) (k : ∀ D, pullback a (F D) = F (pullback b D)) :
    ∃! f : Y →σ X, pullback f = F := by
  apply (pullback_iff_opens h).mpr
  exact (Observable.laws_of_coframe h).equivariant fit faith basis
    (fun y => ⟨_,h.isCompl (openSub_isCompl_closedSub y)⟩) erg onto
    (fun y => by rw [Function.comp_apply,k,pullback_openSub]; rfl)

theorem transfer_ergodic (erg : Observable.OpenErgodic a) {f : Y →σ X}
    (i : Function.Injective f) (k : a.comp f = f.comp b) : Observable.OpenErgodic b := by
  intro y le n
  have m : a (f y) ≤ f y := (DFunLike.congr_fun k y).le.trans (f.monotone le)
  have nz : f y ≠ ⊥ := fun e => n (i (e.trans f.map_bot.symm))
  exact i ((erg _ m nz).trans f.map_top.symm)

theorem conjugate_opens (fit : IsFitted X) (faith : Random.IsFaithful μ)
    (basis : SigmaFrame.HasCountableBasis X) (g : ClopenGenerated X)
    {ν : SigmaValuation Y} [IsFiniteValuation ν] (fy : IsFitted Y)
    (ny : Random.IsFaithful ν) (by' : SigmaFrame.HasCountableBasis Y) (gy : ClopenGenerated Y)
    (erg : Observable.OpenErgodic a) (ia : Function.Bijective a) (ib : Function.Bijective b)
    (e : SigmaSublocale Y ≃o L) (k : ∀ D, pullback a (e D) = e (pullback b D)) :
    Set.range (e ∘ openSub) = Set.range openSub := by
  let := gy.regular
  obtain ⟨f,h,_⟩ := equivariant_pullback fit faith basis erg ib.surjective
    (IsCoframeMap.of_iso e) k
  have i : Function.Injective f := by
    intro x y eq
    apply openSub_injective
    apply e.injective
    rw [← h,pullback_openSub,pullback_openSub,eq]
  have r := transfer_ergodic erg i ((pullback_commutes_iff f).mp (by rw [h]; exact k))
  ext y
  obtain ⟨x,rfl⟩ := e.surjective y
  rw [← recover_opens fit faith basis ia erg g,invariant_opens_iff e k,
    recover_opens fy ny by' ib r gy]
  exact ⟨fun ⟨u,m⟩ => ⟨u,e.injective m⟩,fun ⟨u,m⟩ => ⟨u,congrArg e m⟩⟩

end SigmaSublocale
end
