/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.CoframeLifting
import LocaleLean.Integration.ExtensionTransport

/-! # Passing between region probabilities and observable probabilities

Every probability on the observable logic can be used in the region
model whenever the lattice has a faithful finite fitted presentation.
Neither fittedness nor a basis is required of the current presentation.
-/

open scoped ENNReal
open SigmaValuation SigmaCompleteLattice NullMixtures
noncomputable section

open Observable
namespace ProbabilityLaw
variable {L M : Type*} [SigmaCompleteLattice L] [SigmaCompleteLattice M]
  {X Y : Type*} [SigmaFrame X] [SigmaFrame Y]
  {i : X → L} {j : Y → M}
  {R : ProbabilityLaw L → ProbabilityLaw L → Prop}
  {T : ProbabilityLaw M → ProbabilityLaw M → Prop}
  {F : ProbabilityLaw L → ProbabilityLaw M}

theorem transport_mix {H : SigmaSublocale Y → SigmaSublocale X} (h : Order.IsCoframeMap H)
    (p q : ProbabilityLaw X) : transport h (mix p q) = mix (transport h p) (transport h q) := by
  have k : (mix p q).finite + (mix p q).finite = p.finite + q.finite := by
    apply FiniteLaw.ext
    intro x
    change mix p q x + mix p q x = p x + q x
    rw [mix_apply,← mul_two,mul_assoc,ENNReal.inv_mul_cancel (by simp) (by simp),mul_one]
  have e := congrArg (fun z => FiniteLaw.transport z h) k
  simp only [FiniteLaw.transport_add] at e
  apply ext
  intro y
  rw [mix_apply,← double (transport h (mix p q)) y]
  exact congrArg (fun z : FiniteLaw Y => z y * 2⁻¹) e

theorem transport_pullback (g : Y →σ X) (p : ProbabilityLaw X) (y : Y) :
    transport (SigmaSublocale.coframe_pullback g) p y = p (g y) :=
  p.finite.transport_pullback _ _

theorem lifts_of_prices {K : ProbabilityLaw X → ProbabilityLaw Y}
    (g : Y →σ X) (e : ∀ p y, K p y = p (g y)) : Lifts mix mix K := by
  have k : K = transport (SigmaSublocale.coframe_pullback g) :=
    funext fun p => ext fun y => (e p y).trans (transport_pullback _ _ _).symm
  rw [k]
  exact lifts_transport _

/-- All abstract laws on the recovered logic occur among the given probabilities. -/
def Full (i : X → L) := ∀ q : ProbabilityLaw X, ∃ p : ProbabilityLaw L, ∀ x, p (i x) = q x

theorem full_self : Full (id : X → X) := fun q => ⟨q,fun _ => rfl⟩

theorem full_presentation {L : Type*} [Order.Coframe L] (e : SigmaSublocale X ≃o L)
    (u : UniversalExtension X) : Full (e ∘ SigmaSublocale.openSub) := by
  intro q
  let ρ := (u q.finite).extension
  have t : ρ ⊤ = 1 := q.finite.price_top.trans q.top
  refine ⟨⟨ρ.reindex e.symm,⟨?_⟩⟩,fun x => ?_⟩
  · change ρ (e.symm ⊤) = 1
    rw [e.symm.map_top,t]
  change ρ (e.symm (e (SigmaSublocale.openSub x))) = q x
  rw [e.symm_apply_apply]
  exact q.finite.price_open _

theorem full_region {S : Set (SigmaSublocale X)} (μ : SigmaValuation X) [μ.IsFiniteValuation]
    (fit : SigmaSublocale.IsFitted X) (faith : Random.IsFaithful μ) (h : KernelFamily S) :
    letI := h.logic
    Full (Subtype.val : S → SigmaSublocale X) := by
  let := h.logic
  let k := h.presents μ fit (OrderIso.refl _) faith
  have d := full_presentation k.iso (UniversalExtension.of_fitted_presentation k.iso fit)
  have e : k.iso ∘ SigmaSublocale.openSub = Subtype.val := funext k.iso_open
  rwa [e] at d

namespace Model
variable (a : Model i R) (b : Model j T)
include a

def read (a : Model i R) (p : ProbabilityLaw L) : ProbabilityLaw X :=
  (a.evaluates p).choose

theorem read_apply (p : ProbabilityLaw L) (x : X) : a.read p x = p (i x) :=
  ((a.evaluates p).choose_spec x).symm

theorem read_mix (p q : ProbabilityLaw L) : a.read (mix p q) = mix (a.read p) (a.read q) := by
  ext x
  rw [read_apply,mix_apply,mix_apply,read_apply,read_apply]

theorem read_injective : Function.Injective a.read :=
  fun p q h => a.separates p q fun x => by rw [← a.read_apply,← a.read_apply,h]

def equiv (a : Model i R) (d : Full i) : ProbabilityLaw L ≃ ProbabilityLaw X :=
  Equiv.ofBijective a.read ⟨a.read_injective,fun q => by
    obtain ⟨p,h⟩ := d q
    exact ⟨p,ext fun x => (a.read_apply p x).trans (h x)⟩⟩

theorem read_iso (d : Full i) : IsIso mix R mix Same (a.equiv d) := by
  refine ⟨a.read_mix,fun p q => ?_⟩
  change R p q ↔ Same (a.read p) (a.read q)
  simp only [a.relation,Same,read_apply]

include b

theorem action (d : Full j) (g : Y →σ X) :
    ∃! K : ProbabilityLaw L → ProbabilityLaw M, ∀ p y, K p (j y) = p (i (g y)) := by
  choose K k using fun p => d (transport (SigmaSublocale.coframe_pullback g) (a.read p))
  have e (p y) : K p (j y) = p (i (g y)) := by rw [k,transport_pullback,read_apply]
  exact ⟨K,e,fun H t => funext fun p => b.separates _ _ fun y => (t p y).trans (e p y).symm⟩

end Model

end ProbabilityLaw
end
