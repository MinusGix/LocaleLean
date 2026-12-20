/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.FaceRepresentation
import LocaleLean.Integration.TransportProbability

/-! # Probability laws as normal probabilities on the band algebra

Normality passes to every sublaw. Consequently the space of normal
probabilities is closed under taking either half of a fair splitting.
-/

open scoped ENNReal
open SigmaCompleteLattice
noncomputable section
namespace SigmaValuation.FiniteLaw
variable {X : Type*} [SigmaFrame X]
  {μ ν ρ τ : FiniteLaw X} {A B : SigmaSublocale X}

theorem normal_down {D : Type*} [Order.Frame D] {θ η : FiniteLaw D} (l : θ ≤ η)
    (h : η.val.IsContinuous) : θ.val.IsContinuous := by
  intro S d n
  refine le_antisymm ?_ (iSup₂_le fun _ m => θ.mono (le_sSup m))
  obtain ⟨τ,rfl⟩ := le_iff_exists.mp l
  apply (ENNReal.add_le_add_iff_right (τ.ne_top (sSup S))).mp
  rw [← add_apply,h _ d n]
  exact iSup₂_le fun x k => add_le_add (le_iSup₂_of_le x k le_rfl)
    (τ.mono (le_sSup k))

end SigmaValuation.FiniteLaw
end

open scoped ENNReal
open SigmaValuation SigmaCompleteLattice NullMixtures
noncomputable section

namespace ProbabilityLaw
open FiniteLaw
variable {X : Type*} [SigmaFrame X] {p q r : ProbabilityLaw X}
  {W : Set (ProbabilityLaw X)} {μ ν : FiniteLaw X}
variable {a b : ProbabilityLaw (Band X)}

def onBands (p : ProbabilityLaw X) : ProbabilityLaw (Band X) :=
  ⟨p.finite.bandLaw.val,⟨p.finite.bandLaw_top.trans p.top⟩⟩

theorem onBands_apply (p : ProbabilityLaw X) (U : Band X) :
    p.onBands U = p.finite.bandLaw U := rfl

theorem onBands_normal (p : ProbabilityLaw X) :
    p.onBands.val.IsContinuous := p.finite.bandLaw_continuous

theorem onBands_observation (p : ProbabilityLaw X) (x : X) :
    p.onBands (Band.observations X x) = p x := Band.observation_price _ _

theorem onBands_injective : Function.Injective (onBands (X := X)) :=
  fun p q h => ext fun x => by rw [← onBands_observation p,h,onBands_observation]

theorem onBands_zero (p : ProbabilityLaw X) (U : Band X) :
    p.onBands U = 0 ↔ p ∈ (face Uᶜ).val := bandLaw_zero.trans mem_face.symm

theorem onBands_one (p : ProbabilityLaw X) (U : Band X) :
    p.onBands U = 1 ↔ p ∈ (face U).val := by
  rw [onBands_apply,mem_face,← bandLaw_full,finite_apply,top]

theorem mix_sum : p = mix q r ↔ p.finite + p.finite = q.finite + r.finite := by
  constructor
  · rintro rfl
    apply FiniteLaw.ext
    intro x
    simp only [FiniteLaw.add_apply,finite_apply,mix_apply,← mul_two,mul_assoc,
      ENNReal.inv_mul_cancel (by simp : (2 : ℝ≥0∞) ≠ 0) (by simp),mul_one]
  intro h
  apply ext
  intro x
  rw [mix_apply,← finite_apply q,← finite_apply r,← FiniteLaw.add_apply,← h]
  exact (double p x).symm

theorem onBands_mix (p q : ProbabilityLaw X) :
    (mix p q).onBands = mix p.onBands q.onBands := by
  rw [mix_sum]
  change (mix p q).finite.bandLaw + (mix p q).finite.bandLaw =
    p.finite.bandLaw + q.finite.bandLaw
  rw [← bandLaw_add,← bandLaw_add,mix_sum.mp rfl]

def onObservations (a : ProbabilityLaw (Band X)) := push (Band.observations X) a

theorem onObservations_apply (a : ProbabilityLaw (Band X)) (x : X) :
    a.onObservations x = a (Band.observations X x) := rfl

theorem onObservations_mix (a b : ProbabilityLaw (Band X)) :
    (mix a b).onObservations = mix a.onObservations b.onObservations :=
  ext fun _ => rfl

@[simp] theorem recover_prob (p : ProbabilityLaw X) : p.onBands.onObservations = p :=
  ext (onBands_observation p)

theorem normal_prob (k : a.val.IsContinuous) : a.onObservations.onBands = a := by
  have e : a.onObservations.finite = a.finite.pushAlong (Band.observations X) :=
    FiniteLaw.ext fun x => (pushAlong_apply a.finite (Band.observations X) x).symm
  exact finite_injective (show a.onObservations.finite.bandLaw = a.finite by
    rw [e,Band.normal_unique _ k])

def normalIso (X : Type*) [SigmaFrame X] :
    ProbabilityLaw X ≃ {a : ProbabilityLaw (Band X) // a.val.IsContinuous} where
  toFun p := ⟨_,p.onBands_normal⟩
  invFun a := a.val.onObservations
  left_inv := recover_prob
  right_inv a := Subtype.ext (normal_prob a.property)

theorem lifts_onBands : Lifts mix mix (onBands (X := X)) := by
  intro p a b e
  have t : a.finite + b.finite = (p.finite + p.finite).bandLaw := by
    rw [bandLaw_add]
    exact (mix_sum.mp e).symm
  have k : (a.finite + b.finite).val.IsContinuous := t.symm ▸ bandLaw_continuous _
  have u := normal_down (le_sum _ _) k
  have v := normal_down ((le_sum _ _).trans (add_comm _ _).le) k
  refine ⟨a.onObservations,b.onObservations,?_,normal_prob u,normal_prob v⟩
  rw [← onObservations_mix,← e,recover_prob]

end ProbabilityLaw
end
