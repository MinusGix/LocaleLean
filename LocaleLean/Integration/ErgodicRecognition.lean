/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.ErgodicTests

/-! # Recovering the observable logic from one ergodic automorphism

This theorem uses no prices in its construction. The existence of
a faithful finite law is a hypothesis for correctness.
-/

open LocaleLean.Integration Order SigmaValuation SigmaCompleteLattice
noncomputable section
namespace SigmaSublocale
variable {X Y : Type*} [SigmaFrame X] [SigmaFrame Y]
local notation "L" => SigmaSublocale X
local notation "B" => Clopen (SigmaSublocale X)

def observedClopens (X : Type*) [SigmaFrame X] : Set (SigmaSublocale X) :=
  {D | ∃ y : Clopen X, openSub y.elt = D}

theorem observedAlgebra : TestAlgebra (observedClopens X) where
  bot := ⟨⊥,openSub_bot⟩
  inf := by
    rintro _ _ ⟨u,rfl⟩ ⟨v,rfl⟩
    exact ⟨u ⊓ v,openSub_inf _ _⟩
  sup := by
    rintro _ _ ⟨u,rfl⟩ ⟨v,rfl⟩
    exact ⟨u ⊔ v,openSub_sup _ _⟩
  compl := by
    rintro _ ⟨u,rfl⟩
    refine ⟨_,⟨uᶜ,rfl⟩,IsCompl.of_eq ?_ ?_⟩
    · change _ ⊓ openSub u.compl = _
      rw [← openSub_inf,u.isCompl'.inf_eq_bot,openSub_bot]
    change _ ⊔ openSub u.compl = _
    rw [← openSub_sup,u.isCompl'.sup_eq_top,openSub_top]
  countable v h := by
    choose a t using (show ∀ n, ∃ x : Clopen X, openSub x.elt = v n from h)
    have e : openSub (σSup fun n => (a n).elt) = ⨆ n, v n := by
      rw [openSub_σSup,iSup_eq_sSup]
      exact iSup_congr t
    rw [← e]
    exact ⟨_,openSub_isCompl_closedSub _⟩

theorem observed_predecessors {g : X →σ X} (k : Function.Bijective g) :
    HasPredecessors (pullback g) (observedClopens X) := by
  rintro _ ⟨x,rfl⟩
  obtain ⟨u,h⟩ := k.2 x.elt
  obtain ⟨v,t⟩ := k.2 x.compl
  have c : IsCompl u v :=
    IsCompl.of_eq (k.1 (by rw [g.map_inf,h,t,x.isCompl'.inf_eq_bot,g.map_bot]))
      (k.1 (by rw [g.map_sup,h,t,x.isCompl'.sup_eq_top,g.map_top]))
  exact ⟨_,⟨⟨u,v,c⟩,rfl⟩,(pullback_openSub _ u).trans (congrArg openSub h)⟩

variable {g : X →σ X}

theorem clopens_of_observable (k : Function.Bijective g)
    (h : ∀ S, TestAlgebra S → HasPredecessors (pullback g) S → S ⊆ Set.range openSub) :
    InvariantTests (pullback g) = observedClopens X := by
  refine Set.Subset.antisymm ?_
    (fun _ h => ⟨_,observedAlgebra,observed_predecessors k,h⟩)
  rintro _ ⟨S,t,a,m⟩
  have l := h S t a
  obtain ⟨y,n,c⟩ := t.compl _ m
  obtain ⟨u,rfl⟩ := l m
  obtain ⟨v,rfl⟩ := l n
  exact ⟨⟨u,v,IsCompl.of_eq (openSub_injective (by rw [openSub_inf,c.inf_eq_bot,openSub_bot]))
    (openSub_injective (by rw [openSub_sup,c.sup_eq_top,openSub_top]))⟩,rfl⟩

theorem opens_of_clopens (e : InvariantTests (pullback g) = observedClopens X)
    (b : ClopenGenerated X) :
    InvariantOpens (pullback g) = Set.range openSub := by
  ext D
  unfold InvariantOpens
  rw [e]
  constructor
  · rintro ⟨v,t,rfl⟩
    choose a h using (show ∀ n, ∃ x : Clopen X, openSub x.elt = v n from t)
    refine ⟨σSup (fun n => (a n).elt),?_⟩
    rw [openSub_σSup,iSup_eq_sSup]
    exact iSup_congr h
  rintro ⟨u,rfl⟩
  obtain ⟨t,rfl⟩ := b u
  refine ⟨fun i => openSub (t i).elt,fun i => ⟨t i,rfl⟩,?_⟩
  rw [openSub_σSup,iSup_eq_sSup]
  rfl

variable {μ : SigmaValuation X} [IsFiniteValuation μ] (fit : IsFitted X)
    (faith : Random.IsFaithful μ) (basis : SigmaFrame.HasCountableBasis X)
    (k : Function.Bijective g) (erg : Observable.OpenErgodic g)
include fit faith basis k erg

theorem recover_clopens :
    InvariantTests (pullback g) = observedClopens X :=
  clopens_of_observable k fun _ t => t.observable fit faith basis erg

theorem recover_opens (b : ClopenGenerated X) :
    InvariantOpens (pullback g) = Set.range openSub :=
  opens_of_clopens (recover_clopens fit faith basis k erg) b

end SigmaSublocale
end
