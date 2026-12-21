/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.FacePullback

/-! # Preserving and lifting midpoints characterizes complete Boolean maps

Every such probability map is represented by one complete lattice
homomorphism on the band algebras in the opposite direction. Conversely
every complete Boolean map acts on the probabilities this way.
-/

open scoped ENNReal
open SigmaValuation SigmaCompleteLattice NullMixtures
noncomputable section


namespace CompleteLatticeHom
variable {D E : Type*} [Order.Frame D] [Order.Frame E]

def asSigma (g : CompleteLatticeHom D E) : D →σ E where
  toFun := g
  map_bot' := map_bot g
  map_top' := map_top g
  map_inf' := map_inf g
  map_σSup' f := map_iSup g f

theorem normal {θ : FiniteLaw E} (g : CompleteLatticeHom D E)
    (k : θ.val.IsContinuous) : (θ.pushAlong g.asSigma).val.IsContinuous := by
  intro S d n
  have b := k _ (d.mono_comp (show Monotone g from g.asSigma.monotone)) (n.image g)
  rw [iSup_image] at b
  change θ.pushAlong g.asSigma (sSup S) = ⨆ a ∈ S, θ.pushAlong g.asSigma a
  rw [FiniteLaw.pushAlong_apply]
  change θ (g (sSup S)) = _
  rw [map_sSup,b]
  exact iSup_congr fun a => iSup_congr fun _ =>
    (FiniteLaw.pushAlong_apply θ g.asSigma a).symm

end CompleteLatticeHom

namespace ProbabilityLaw
open FiniteLaw
variable {X Y Z : Type*} [SigmaFrame X] [SigmaFrame Y] [SigmaFrame Z]
  {F : ProbabilityLaw X → ProbabilityLaw Y} {p q : ProbabilityLaw X}
  {U V : Band X} {h : CompleteLatticeHom (Band Y) (Band X)}

def act {D E : Type*} [SigmaFrame D] [SigmaFrame E] (g : E →σ D) :
    ProbabilityLaw D → ProbabilityLaw E := transport (SigmaSublocale.coframe_pullback g)

theorem act_apply {D E : Type*} [SigmaFrame D] [SigmaFrame E] (g : E →σ D)
    (p : ProbabilityLaw D) (y : E) : act g p y = p (g y) := transport_pullback g p y

def pushBands (h : CompleteLatticeHom (Band Y) (Band X)) (p : ProbabilityLaw X) :=
  (act h.asSigma p.onBands).onObservations

theorem act_normal (h : CompleteLatticeHom (Band Y) (Band X)) (p : ProbabilityLaw X) :
    (act h.asSigma p.onBands).val.IsContinuous :=
  h.normal (θ := p.finite.bandLaw) p.onBands_normal

theorem pushBands_price (h : CompleteLatticeHom (Band Y) (Band X)) (p : ProbabilityLaw X)
    (U : Band Y) : (pushBands h p).onBands U = p.onBands (h U) := by
  rw [pushBands,normal_prob (act_normal h p),act_apply]
  rfl

theorem pushBands_observation (h : CompleteLatticeHom (Band Y) (Band X))
    (p : ProbabilityLaw X) (y : Y) :
    pushBands h p y = p.onBands (h (Band.observations Y y)) := by
  rw [← pushBands_price,onBands_observation]

theorem eq_pushBands :
    F = pushBands h ↔ ∀ p U, (F p).onBands U = p.onBands (h U) :=
  ⟨fun e => e.symm ▸ pushBands_price h,
    fun k => funext fun p => onBands_injective (ext fun U =>
      (k p U).trans (pushBands_price _ _ _).symm)⟩

theorem pushBands_injective :
    Function.Injective (pushBands (X := X) (Y := Y)) :=
  fun _ _ e => CompleteLatticeHom.ext fun U =>
    band_ext fun p => (pushBands_price _ _ _).symm.trans ((eq_pushBands.mp e) p U)

theorem pushBands_mix (h : CompleteLatticeHom (Band Y) (Band X)) (p q : ProbabilityLaw X) :
    pushBands h (mix p q) = mix (pushBands h p) (pushBands h q) := by
  ext y
  simp only [pushBands_observation,onBands_mix,mix_apply]

theorem pushBands_lift (h : CompleteLatticeHom (Band Y) (Band X)) :
    Lifts mix mix (pushBands h) := by
  intro p x y e
  let g := h.asSigma.comp (Band.observations Y)
  have b (p : ProbabilityLaw X) : pushBands h p = act g p.onBands := by
    apply ext
    intro y
    rw [pushBands_observation,act_apply]
    rfl
  rw [b] at e
  obtain ⟨s,t,l,u,v⟩ := lifts_transport (SigmaSublocale.coframe_pullback g) _ _ _ e
  obtain ⟨q,r,a,k,j⟩ := lifts_onBands p s t l
  refine ⟨q,r,a,?_,?_⟩
  · rw [b,k]; exact u
  rw [b,j]; exact v

theorem maps_iff :
    ((∀ p q, F (mix p q) = mix (F p) (F q)) ∧ Lifts mix mix F) ↔
      ∃! h : CompleteLatticeHom (Band Y) (Band X), F = pushBands h := by
  constructor
  · rintro ⟨a,l⟩
    exact ⟨pullBands a l,eq_pushBands.mpr (pulls a l),fun _ k =>
      unique_pull a l (eq_pushBands.mp k)⟩
  rintro ⟨h,rfl,_⟩
  exact ⟨pushBands_mix h,pushBands_lift h⟩

@[simp] theorem pushBands_id (X : Type*) [SigmaFrame X] :
    pushBands (CompleteLatticeHom.id (Band X)) = id :=
  (eq_pushBands.mpr fun _ _ => rfl).symm

theorem pushBands_comp (g : CompleteLatticeHom (Band Y) (Band X))
    (k : CompleteLatticeHom (Band Z) (Band Y)) :
    pushBands (g.comp k) = pushBands k ∘ pushBands g := by
  symm
  apply eq_pushBands.mpr
  intro p U
  rw [Function.comp_apply,pushBands_price,pushBands_price]
  rfl

end ProbabilityLaw
end
