/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LocaleLean contributors
-/
import LocaleLean.Integration.CoframeLaws
import LocaleLean.Integration.OutsideProbability
import LocaleLean.Measure.PointfreeZeroOne

/-! # Uniqueness of the invariant law gives the zero-one law

Suppose a finite valuation `μ` is the only invariant valuation of its
total mass whose random sublocale lies in `Ran μ`. Then every stable
sublocale is null or contains `Ran μ`. The family of maps need not be
closed under composition.

If `Z` is stable but not null, conditioning on `Z` gives an invariant law.
By uniqueness it is `μ`, so every open neighbourhood of `Z` has full measure.
-/

open scoped ENNReal
open SigmaSublocale SigmaCompleteLattice Order
namespace SigmaValuation
variable {X ι : Type*} [SigmaFrame X] {μ : SigmaValuation X} [IsFiniteValuation μ]
  {a : ι → X →σ X}

/-- A map that preserves the prices of opens preserves the prices of all sublocales. -/
theorem outerSub_pullback (fit : IsFitted X) {f : X →σ X} (pres : ∀ u, μ (f u) = μ u)
    (Z : SigmaSublocale X) : μ.outerSub (pullback f Z) = μ.outerSub Z := by
  rw [(coframe_pullback f).outer μ fit fit]
  congr 1
  apply SigmaValuation.ext
  intro u
  rw [IsCoframeMap.law_apply, pullback_openSub, outerSub_openSub, pres]

/-- Conditioning on a stable sublocale keeps the law invariant. -/
theorem outerSub_inf_map (fit : IsFitted X) {f : X →σ X} (pres : ∀ u, μ (f u) = μ u)
    {Z : SigmaSublocale X} (st : Z ≤ pullback f Z) (u : X) :
    μ.outerSub (Z ⊓ openSub (f u)) = μ.outerSub (Z ⊓ openSub u) := by
  have le (D : SigmaSublocale X) :
      μ.outerSub (Z ⊓ pullback f D) ≤ μ.outerSub (Z ⊓ D) := by
    rw [← outerSub_pullback fit pres (Z ⊓ D), (coframe_pullback f).map_inf]
    exact outerSub_mono μ (inf_le_inf_right _ st)
  have split (v : X) : μ.outerSub (Z ⊓ openSub v) + μ.outerSub (Z ⊓ closedSub v) =
      μ.outerSub Z := by
    rw [outerSub_modular μ fit, ← inf_sup_left, openSub_sup_closedSub, inf_top_eq]
    have e : Z ⊓ openSub v ⊓ (Z ⊓ closedSub v) = ⊥ := bot_unique
      ((inf_le_inf inf_le_right inf_le_right).trans (openSub_inf_closedSub_eq_bot v).le)
    rw [e, outerSub_bot, add_zero]
  have o := le (openSub u)
  have c := le (closedSub u)
  rw [pullback_openSub] at o
  rw [pullback_closedSub] at c
  refine le_antisymm o ?_
  have fin : μ.outerSub (Z ⊓ closedSub u) ≠ ⊤ :=
    ne_top_of_le_ne_top (measure_ne_top μ ⊤) (outerSub_le_top μ _)
  refine (ENNReal.add_le_add_iff_right fin).mp ?_
  rw [split u, ← split (f u)]
  exact add_le_add le_rfl c

/-- The mass of `Z` as a valuation on opens. -/
noncomputable def partLaw (fit : IsFitted X) (μ : SigmaValuation X) (Z : SigmaSublocale X) :
    SigmaValuation X where
  toFun u := μ.outerSub (Z ⊓ openSub u)
  map_bot' := by rw [openSub_bot, inf_bot_eq, outerSub_bot]
  monotone' _ _ h := outerSub_mono μ (inf_le_inf_left _ (openSub_mono h))
  modular' u v := by
    rw [outerSub_modular μ fit, openSub_sup, openSub_inf, ← inf_sup_left, inf_inf_inf_comm,
      inf_idem]
  σcontinuous' f m := by
    rw [inf_openSub_σSup, SigmaSublocale.iSup_eq_sSup]
    exact outerSub_σcontinuous μ fun _ _ h => inf_le_inf_left _ (openSub_mono (m h))

/-- **Uniqueness implies the zero-one law.** -/
theorem zero_one_of_unique (fit : IsFitted X) (pres : ∀ i u, μ (a i u) = μ u)
    (unique : ∀ ν : SigmaValuation X, ν ⊤ = μ ⊤ → Random.ran ν ≤ Random.ran μ →
      (∀ i u, ν (a i u) = ν u) → ν = μ)
    {Z : SigmaSublocale X} (st : Stable a Z) :
    μ.outerSub Z = 0 ∨ Random.ran μ ≤ Z := by
  rw [or_iff_not_imp_left]
  intro pos
  have fin : μ.outerSub Z ≠ ⊤ := ne_top_of_le_ne_top (measure_ne_top μ ⊤) (outerSub_le_top μ _)
  let part := partLaw fit μ Z
  have app (u) : part u = μ.outerSub (Z ⊓ openSub u) := rfl
  have total : part ⊤ = μ.outerSub Z := by rw [app, openSub_top, inf_top_eq]
  let ν := part.times (μ ⊤ / μ.outerSub Z)
  have val (u) : ν u = μ ⊤ / μ.outerSub Z * μ.outerSub (Z ⊓ openSub u) := rfl
  have full {u : X} (h : μ.outerSub (Z ⊓ openSub u) = μ.outerSub Z) : ν u = μ ⊤ := by
    rw [val, h, ENNReal.div_mul_cancel pos fin]
  have top : ν ⊤ = μ ⊤ := full (by rw [openSub_top, inf_top_eq])
  have : IsFiniteValuation ν := ⟨top.trans_ne (measure_ne_top μ _)⟩
  have e : ν = μ := by
    refine unique ν top ?_ fun i u => ?_
    · refine (Random.ran_le_iff_full μ fit ν).mpr fun u hu => (full ?_).trans top.symm
      have m := outerSub_modular μ fit Z (openSub u)
      have t : μ.outerSub (Z ⊔ openSub u) = μ.outerSub (openSub u) :=
        le_antisymm ((outerSub_le_top μ _).trans (hu.ge.trans_eq (outerSub_openSub μ u).symm))
          (outerSub_mono μ le_sup_right)
      rw [t, add_comm] at m
      exact ((ENNReal.add_right_inj (by rw [outerSub_openSub]; exact measure_ne_top μ _)).mp m).symm
    · rw [val, val, outerSub_inf_map fit (pres i) (st i)]
  refine fit _ _ fun u hu => (Random.ran_le_openSub_iff μ fit u).mpr ?_
  rw [← e, top]
  exact full (congrArg _ (inf_eq_left.mpr hu))

end SigmaValuation
