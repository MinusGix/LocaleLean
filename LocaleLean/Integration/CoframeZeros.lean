/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.ComplementedZeros
import LocaleLean.Integration.DeterministicProbabilities

/-! # Recognizing σ-locale maps among coframe maps by zero agreement

Only the input logic for the probabilities needs a faithful finite
law. Zero agreement on every transported pair tests the condition.
Knowing the zero class of each output even identifies the coframe map.
-/

open scoped ENNReal
open SigmaValuation SigmaCompleteLattice NullMixtures
noncomputable section

namespace ProbabilityLaw
open SigmaSublocale (pullback openSub coframe_pullback pullback_iff_opens)
variable {X Y : Type*} [SigmaFrame X] [SigmaFrame Y]
  {F G : SigmaSublocale Y → SigmaSublocale X} (h : Order.IsCoframeMap F)
  (μ : SigmaValuation X) [μ.IsFiniteValuation] (faith : Random.IsFaithful μ)
include faith

theorem determines_coframe (k : Order.IsCoframeMap G)
    (e : ∀ p, Same (transport h p) (transport k p)) : F = G := by
  apply Observable.coframe_ext h k
  intro y
  refine complemented_eq μ faith ⟨_,h.isCompl (openSub_isCompl_closedSub _)⟩
    ⟨_,k.isCompl (openSub_isCompl_closedSub _)⟩ fun p => ?_
  rw [← transport_apply h,← transport_apply k]
  exact e p y

theorem observable_image (y : Y) :
    F (openSub y) ∈ Set.range openSub ↔
      ∀ p q, Same p q → transport h p y = 0 → transport h q y = 0 := by
  constructor
  · rintro ⟨x,t⟩ p q k
    rw [transport_apply,transport_apply,← t,FiniteLaw.price_open,FiniteLaw.price_open]
    exact (k x).mp
  intro t
  let W := transport h ⁻¹' zeroSet y
  have a := open_model μ faith
  have m : W ∈ family mix Same :=
    (a.family_iff_face μ faith).mpr ⟨(zero_face y).pre (transport_mix h),t⟩
  obtain ⟨x,e⟩ := (Set.ext_iff.mp a.represents.image W).mpr m
  refine ⟨x,complemented_eq μ faith ⟨_,openSub_isCompl_closedSub x⟩
    ⟨_,h.isCompl (openSub_isCompl_closedSub y)⟩ fun p => ?_⟩
  rw [FiniteLaw.price_open,← transport_apply h]
  exact Set.ext_iff.mp e p

theorem locale_iff_respects :
    (∃! g : Y →σ X, pullback g = F) ↔
      ∀ p q, Same p q → Same (transport h p) (transport h q) := by
  rw [pullback_iff_opens h]
  simp only [observable_image h μ faith]
  exact ⟨fun k p q e y => ⟨k y p q e,k y q p fun x => (e x).symm⟩,
    fun k y p q e => (k p q e y).mp⟩

theorem locale_iff_deterministic :
    (∃! g : Y →σ X, pullback g = F) ↔
      Deterministic mix Same mix Same (transport h) := by
  rw [locale_iff_respects h μ faith]
  exact ⟨fun k => ⟨transport_mix h,k,lifts_transport h⟩,fun k => k.respects⟩

end ProbabilityLaw
end
