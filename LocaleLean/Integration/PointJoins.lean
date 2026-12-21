/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.PointExtension
import LocaleLean.PullbackSublocale

/-! # Which atoms can carry mass without a basis hypothesis?

An atom can be charged by a finite law on regions exactly if it detects
countable joins. This is also the criterion for its Dirac law to have
a cocontinuous extension. It passes from a space to a sublocale at
any point of the sublocale.
-/

open SigmaCompleteLattice
open scoped ENNReal
namespace SigmaValuation

variable {L : Type*} [Order.Coframe L] {P : L}

/-- Here detection concerns all sequences, whether increasing or not. -/
def DetectsJoins (P : L) := ∀ f : ℕ → L, P ≤ σSup f → ∃ i, P ≤ f i

theorem StablySigmaContinuous.detects {ρ : SigmaValuation L} (st : ρ.StablySigmaContinuous)
    (a : IsAtom P) (pos : ρ P ≠ 0) : DetectsJoins P := by
  intro f l
  by_contra! bad
  have miss (n) : ¬ P ≤ partialSup f n := by
    induction n with
    | zero => exact fun h => a.ne_bot (bot_unique h)
    | succ n ih =>
      rw [partialSup_succ,atom_or a]
      exact not_or.mpr ⟨bad n,ih⟩
  have z (n) : ρ (P ⊓ partialSup f n) = 0 := by
    rw [(a.le_iff.mp inf_le_left).resolve_right
      (fun e => miss n (e.ge.trans inf_le_right)),ρ.map_bot]
  have m := st P _ (partialSup_mono f)
  rw [← σSup_eq_σSup_partialSup,inf_eq_left.mpr l] at m
  exact pos (by simpa only [z,iSup_const] using m)

namespace FiniteLaw
open SigmaSublocale (kernel directImage)
variable {X Y : Type*} [SigmaFrame X] [SigmaFrame Y] (p : Point X)

open Classical in
theorem point_price (Z : SigmaSublocale X) :
    (pointLaw p).price Z = if kernel p ≤ Z then 1 else 0 := by
  split
  next l =>
    exact (full_iff.mpr ((point_carrier p).le.trans l)).trans
      (IsProbabilityValuation.measure_top (μ := dirac p))
  next n =>
    refine price_zero_iff.mpr fun θ h k => eq_zero_of_carrier ?_
    exact (p.kernel_atom.le_iff.mp ((carrier_mono h).trans (point_carrier p).le)).resolve_right
      (fun e => n (e.ge.trans k))

theorem point_iff_detects : (pointLaw p).BooleanContinuity ↔ DetectsJoins (kernel p) := by
  constructor
  · intro h
    apply h.stable.detects p.kernel_atom
    simp [BooleanContinuity.apply,point_price]
  intro k
  apply (boolean_iff_tests _).mpr
  intro c _ _
  classical
  rw [point_price]
  split
  next le =>
    obtain ⟨i,l⟩ := k _ le
    refine le_antisymm (le_iSup_of_le i (by simp [point_price,l])) (iSup_le fun i => ?_)
    rw [point_price]
    split <;> simp
  next n =>
    refine le_antisymm zero_le (iSup_le fun i => ?_)
    have miss : ¬ kernel p ≤ c i := fun l => n (l.trans (le_σSup c i))
    simp [point_price,miss]

theorem point_iff_charged : (pointLaw p).BooleanContinuity ↔
    ∃ ρ : SigmaValuation (SigmaSublocale X), ρ.IsFiniteValuation ∧ ρ (kernel p) ≠ 0 := by
  refine ⟨fun h => ⟨h.extension,inferInstance,by simp [BooleanContinuity.apply,point_price]⟩,?_⟩
  rintro ⟨ρ,_,pos⟩
  exact (point_iff_detects p).mpr (ρ.stablySigmaContinuous_of_finite.detects p.kernel_atom pos)

/-- Taking the image of a sequence of regions along a sublocale inclusion
transfers countable join detection back to the smaller space. -/
theorem point_on_quotient (f : Y →σ X) (s : Function.Surjective f)
    (h : (pointLaw (p.comp f)).BooleanContinuity) : (pointLaw p).BooleanContinuity := by
  apply (point_iff_detects p).mpr
  intro a l
  have e : directImage f (σSup a) = σSup (directImage f ∘ a) := by
    change directImage f (⨆ i, a i) = ⨆ i, directImage f (a i)
    exact (SigmaSublocale.gc_directImage_pullback f).l_iSup
  have k : kernel (p.comp f) ≤ directImage f (σSup a) :=
    (SigmaSublocale.gc_directImage_pullback f).monotone_l l
  rw [e] at k
  obtain ⟨i,le⟩ := (point_iff_detects _).mp h _ k
  refine ⟨i,fun u v r => ?_⟩
  obtain ⟨u,rfl⟩ := s u
  obtain ⟨v,rfl⟩ := s v
  exact le u v r

end FiniteLaw
end SigmaValuation
