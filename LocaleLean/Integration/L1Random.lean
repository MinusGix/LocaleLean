/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.L1Representation
import Mathlib.Analysis.Normed.Operator.LinearIsometry

/-! # Passing to Ran preserves the whole L¹ space

Lift rational thresholds independently, then take the join of the
corresponding steps. This restores all cut relations at once. Applied
to both accounts, the construction preserves every presentation cost.
-/

open scoped LocaleIntegral ENNReal
namespace LocaleLean
open Integration SigmaValuation
noncomputable section
universe u
variable {X Y : Type u} [SigmaFrame X] [SigmaFrame Y]

theorem LowerFunction.pullback_surjective (π : X →σ Y) (hπ : Function.Surjective π) :
    Function.Surjective (LowerFunction.pullback π) := by
  intro f
  obtain ⟨e, he⟩ := exists_surjective_nat ℚ
  choose U hu using fun n => hπ (f.above (e n))
  let g := fun n => step (e n) (U n)
  have eq (n : ℕ) : (g n).pullback π = step (e n) (f.above (e n)) := by
    ext q
    simp only [g, pullback_above, step_above]
    split_ifs <;> simp [hu]
  refine ⟨supSeq g, ?_⟩
  rw [pullback_supSeq]
  refine le_antisymm (supSeq_le fun n => ?_) ?_
  · rw [eq]
    intro q
    rw [step_above]
    split
    next h => rw [f.negative q h]
    split
    next h => exact f.antitone h.le
    exact bot_le
  · intro q
    rw [f.rounded q]
    apply higher_le
    intro r hr
    obtain ⟨i, rfl⟩ := he r
    refine le_trans ?_ (le_supSeq (fun n => (g n).pullback π) i q)
    rw [eq, step_above, ite_eq_left hr]
    split <;> simp

namespace Integration

theorem ClopenGenerated.map (base : ClopenGenerated X) (π : X →σ Y)
    (hπ : Function.Surjective π) : ClopenGenerated Y := by
  intro V
  obtain ⟨U, rfl⟩ := hπ V
  obtain ⟨C, hc⟩ := base U
  refine ⟨fun i => (C i).map π, ?_⟩
  change SigmaCompleteLattice.σSup (fun i => π (C i).elt) = π U
  rw [← π.map_σSup, hc]

variable {μ : SigmaValuation X} {ν : SigmaValuation Y}

theorem IntegrablePair.pullback_surjective (π : X →σ Y) (hπ : Function.Surjective π)
    (hm : ∀ U, ν (π U) = μ U) :
    Function.Surjective (fun p : IntegrablePair μ => p.pullback π hm) := by
  intro q
  obtain ⟨f, hf⟩ := LowerFunction.pullback_surjective π hπ q.pos
  obtain ⟨g, hg⟩ := LowerFunction.pullback_surjective π hπ q.neg
  exact ⟨⟨f, g,
    by rw [← layerIntegral_pullback μ ν π hm, hf]; exact q.pos_fin,
    by rw [← layerIntegral_pullback μ ν π hm, hg]; exact q.neg_fin⟩, IntegrablePair.ext hf hg⟩

theorem IntegrablePair.cost_pullback (p : IntegrablePair μ) (π : X →σ Y)
    (hm : ∀ U, ν (π U) = μ U) : (p.pullback π hm).cost = p.cost := by
  simp only [cost, pullback, layerIntegral_pullback μ ν π hm]

private theorem quotient_surj (S : SigmaSublocale X) :
    Function.Surjective (SigmaSublocale.Quotient.mkHom S) := by
  intro V
  induction V using SigmaSublocale.Quotient.inductionOn
  exact ⟨_, rfl⟩

theorem ClopenGenerated.quotient (base : ClopenGenerated X) (S : SigmaSublocale X) :
    ClopenGenerated S.Quotient := base.map _ (quotient_surj S)

namespace SignedLayer
variable [IsFiniteValuation μ] (fit : SigmaSublocale.IsFitted X)

theorem toRandom_surjective : Function.Surjective (toRandom (μ := μ) fit) := by
  intro s
  induction s using Quotient.inductionOn with
  | _ q =>
    obtain ⟨p, rfl⟩ := IntegrablePair.pullback_surjective _ (quotient_surj _)
      (Random.quotientValuation_mkHom μ fit) q
    exact ⟨mk p, rfl⟩

@[simp] theorem variation_toRandom (s : SignedLayer μ) :
    (s.toRandom fit).variation = s.variation := by
  have cost (p : IntegrablePair μ) := p.cost_pullback _ (Random.quotientValuation_mkHom μ fit)
  apply le_antisymm
  · refine le_iInf₂ fun p hp => ?_
    rw [← hp, ← cost p]
    exact variation_le _ rfl
  · refine le_iInf₂ fun q hq => ?_
    obtain ⟨p, rfl⟩ := IntegrablePair.pullback_surjective _ (quotient_surj _)
      (Random.quotientValuation_mkHom μ fit) q
    rw [cost]
    exact variation_le p (toRandom_injective fit hq)

def randomEquiv (μ : SigmaValuation X) [IsFiniteValuation μ] (h : SigmaSublocale.IsFitted X) :
    SignedLayer μ ≃ₗᵢ[ℝ] SignedLayer (Random.quotientValuation μ h) :=
  LinearIsometryEquiv.ofSurjective
    { toFun := toRandom h
      map_add' := by
        intro s t
        ext V
        obtain ⟨U, rfl⟩ := quotient_surj (Random.ran μ) V
        simp only [integralOn_toRandom, integralOn_add]
      map_smul' := by
        intro r s
        ext V
        obtain ⟨U, rfl⟩ := quotient_surj (Random.ran μ) V
        simp only [RingHom.id_apply, integralOn_toRandom, integralOn_smul]
      norm_map' := fun s => congrArg ENNReal.toReal (variation_toRandom h s) }
    (toRandom_surjective h)

@[simp] theorem randomEquiv_apply (s : SignedLayer μ) :
    randomEquiv μ fit s = s.toRandom fit := rfl

end SignedLayer
end Integration
end
end LocaleLean
