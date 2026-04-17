/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LocaleLean.Reals.Spatiality
import LocaleLean.CantorSpace
import LocaleLean.Measure.OuterMeasure
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Lebesgue σ-valuation on 𝔏(ℝ)

The Banaschewski–Mulvey frame of reals carries the Lebesgue σ-valuation,
obtained by transporting Mathlib's `MeasureTheory.volume : Measure ℝ` through
the spatialization σ-frame hom `toOpens : Reals →σ Opens ℝ`.

This is the **second non-trivial worked example** of the MRS measure stack
(after Cantor space): a concrete `SigmaValuation` on a non-spatial-in-general
σ-frame, validating the framework in `LocaleLean/Measure/`.

## Main definitions

* `Reals.lebesgue` — the Lebesgue σ-valuation on `Reals`
* `Reals.lebesgueIoo p q` — `lebesgue` restricted to the bounded open `gen p q`
  (a finite valuation)
* `Reals.outerLebesgueFilter` — the outer Lebesgue measure on `OpenFilter Reals`

## Main results

* `Reals.lebesgue_gen` — `lebesgue (gen p q) = ofReal (q - p)`
* `Reals.lebesgue_top` — `lebesgue ⊤ = ⊤`
* `instance : IsSigmaFiniteValuation Reals.lebesgue` — σ-finiteness via `(-n, n)`
* `instance : IsFiniteValuation (Reals.lebesgueIoo p q)` — bounded restriction
  is finite

## References

* [A. Simpson, *Measure, Randomness, and Sublocales*][simpson2011], §2, §5
-/

universe u

namespace Reals

open MeasureTheory TopologicalSpace SigmaCompleteLattice

/-- The Lebesgue σ-valuation on the pointfree frame of reals `Reals`.

Defined by transporting Mathlib's `MeasureTheory.volume` (Lebesgue measure on
`ℝ`) through the spatialization σ-frame hom `toOpens : Reals →σ Opens ℝ`.
The four `SigmaValuation` axioms follow because `toOpens` preserves `⊥`, `⊓`,
`⊔`, and `σSup`, reducing each axiom to the corresponding measure-theoretic
fact about Lebesgue measure on opens of `ℝ`. -/
noncomputable def lebesgue : SigmaValuation Reals where
  toFun a := volume ((toOpens a : Opens ℝ) : Set ℝ)
  map_bot' := by
    change volume ((toOpens ⊥ : Opens ℝ) : Set ℝ) = 0
    rw [SigmaFrameHom.map_bot, Opens.coe_bot]
    exact measure_empty
  monotone' a b h :=
    measure_mono (SetLike.coe_subset_coe.mpr
      (SigmaFrameHomClass.monotone toOpens h))
  modular' a b := by
    change volume ((toOpens a : Opens ℝ) : Set ℝ) +
           volume ((toOpens b : Opens ℝ) : Set ℝ) =
         volume ((toOpens (a ⊔ b) : Opens ℝ) : Set ℝ) +
           volume ((toOpens (a ⊓ b) : Opens ℝ) : Set ℝ)
    rw [SigmaFrameHom.map_sup, SigmaFrameHom.map_inf, Opens.coe_sup, Opens.coe_inf]
    exact (measure_union_add_inter
      ((toOpens a : Opens ℝ) : Set ℝ) (toOpens b).2.measurableSet).symm
  σcontinuous' f hf := by
    rw [SigmaFrameHom.map_σSup]
    -- On `Opens ℝ`, σSup is the complete-lattice ⨆.
    change volume (((⨆ i, toOpens (f i)) : Opens ℝ) : Set ℝ) = _
    rw [Opens.coe_iSup]
    have h_mono : Monotone (fun i => ((toOpens (f i) : Opens ℝ) : Set ℝ)) :=
      fun _ _ h =>
        SetLike.coe_subset_coe.mpr (SigmaFrameHomClass.monotone toOpens (hf h))
    exact h_mono.measure_iUnion

@[simp] theorem lebesgue_apply (a : Reals) :
    lebesgue a = volume ((toOpens a : Opens ℝ) : Set ℝ) := rfl

/-- The Lebesgue valuation of a generator `gen p q` is `q - p` (truncated to `0`
when `q ≤ p`, since `ENNReal.ofReal` truncates negative reals to `0`). -/
@[simp] theorem lebesgue_gen (p q : ℚ) :
    lebesgue (gen p q) = ENNReal.ofReal ((q : ℝ) - (p : ℝ)) := by
  change volume ((toOpens (gen p q) : Opens ℝ) : Set ℝ) = _
  rw [toOpens_gen, intervalOpens_coe, Real.volume_Ioo]

/-- `lebesgue ⊤ = ⊤`: the Lebesgue measure of all of ℝ is infinite. -/
@[simp] theorem lebesgue_top : lebesgue (⊤ : Reals) = ⊤ := by
  change volume ((toOpens ⊤ : Opens ℝ) : Set ℝ) = ⊤
  rw [SigmaFrameHom.map_top, Opens.coe_top]
  exact Real.volume_univ

/-! ### σ-finiteness via bounded intervals -/

/-- The bounded-interval cover `n ↦ gen (-n) n` of `Reals`, used to witness
σ-finiteness of `lebesgue`. -/
private noncomputable def lebesgueCover (n : ℕ) : Reals :=
  gen (-(n : ℚ)) (n : ℚ)

private theorem lebesgueCover_mono : Monotone lebesgueCover := by
  intro m n hmn
  refine gen_le_gen ?_ ?_
  · exact_mod_cast neg_le_neg (Nat.cast_le.mpr hmn : (m : ℚ) ≤ n)
  · exact_mod_cast hmn

private theorem lebesgueCover_σSup : SigmaCompleteLattice.σSup lebesgueCover = ⊤ := by
  apply toOpens_injective
  rw [SigmaFrameHom.map_σSup, SigmaFrameHom.map_top]
  apply Opens.ext
  change (((⨆ n : ℕ, toOpens (lebesgueCover n)) : Opens ℝ) : Set ℝ) = Set.univ
  rw [Opens.coe_iSup]
  apply Set.eq_univ_of_forall
  intro x
  obtain ⟨n, hn⟩ := exists_nat_gt |x|
  refine Set.mem_iUnion.mpr ⟨n, ?_⟩
  change x ∈ (toOpens (gen (-(n : ℚ)) (n : ℚ)) : Set ℝ)
  rw [toOpens_gen, intervalOpens_coe]
  refine ⟨?_, (le_abs_self x).trans_lt (by exact_mod_cast hn)⟩
  have h_neg : -(x : ℝ) < (n : ℝ) := (neg_le_abs x).trans_lt (by exact_mod_cast hn)
  have : -((n : ℝ)) < x := by linarith
  exact_mod_cast this

instance : SigmaValuation.IsSigmaFiniteValuation lebesgue where
  exists_cover :=
    ⟨lebesgueCover, lebesgueCover_mono, lebesgueCover_σSup, fun n => by
      change lebesgue (gen (-(n : ℚ)) (n : ℚ)) ≠ ⊤
      rw [lebesgue_gen]; exact ENNReal.ofReal_ne_top⟩

/-- `lebesgue` is stably σ-continuous (Simpson Lemma 2.8): automatic since
`Reals` is a σ-frame. -/
theorem lebesgue_stablySigmaContinuous :
    SigmaValuation.StablySigmaContinuous lebesgue :=
  SigmaValuation.stablySigmaContinuous_of_sigmaFrame lebesgue

/-! ### Bounded restriction: a finite valuation -/

/-- The Lebesgue σ-valuation restricted to a bounded interval `gen p q`.
This is a *finite* valuation (`IsFiniteValuation` instance below), unlike
`lebesgue` itself which has `lebesgue ⊤ = ⊤`. -/
noncomputable def lebesgueIoo (p q : ℚ) : SigmaValuation Reals :=
  lebesgue.restrict (gen p q)

@[simp] theorem lebesgueIoo_apply (p q : ℚ) (a : Reals) :
    lebesgueIoo p q a = lebesgue (gen p q ⊓ a) := rfl

/-- `lebesgueIoo p q` is finite: `(lebesgueIoo p q) ⊤ = ofReal (q - p) ≠ ⊤`. -/
instance lebesgueIoo_isFiniteValuation (p q : ℚ) :
    SigmaValuation.IsFiniteValuation (lebesgueIoo p q) :=
  SigmaValuation.restrict_isFiniteValuation lebesgue (gen p q) <| by
    rw [lebesgue_gen]; exact ENNReal.ofReal_ne_top

@[simp] theorem lebesgueIoo_top (p q : ℚ) :
    lebesgueIoo p q ⊤ = ENNReal.ofReal ((q : ℝ) - (p : ℝ)) := by
  change lebesgue (gen p q ⊓ ⊤) = _
  rw [inf_top_eq, lebesgue_gen]

/-! ### Outer Lebesgue measure on filters and sublocales

The outer-measure stack from `LocaleLean/Measure/OuterMeasure.lean` applies
verbatim to `lebesgue`, giving outer measures on `OpenFilter Reals` and
`SigmaSublocale Reals` "for free". -/

/-- The outer Lebesgue measure on filters of `Reals`: `μ°(F) = ⨅ {μ U | U ∈ F}`.
A `SigmaValuation` on `OpenFilter Reals` by Simpson's Prop 5.2. -/
noncomputable def outerLebesgueFilter : SigmaValuation (OpenFilter Reals) :=
  lebesgue.outerFilterValuation

@[simp] theorem outerSub_lebesgue_openSub_gen (p q : ℚ) :
    lebesgue.outerSub (SigmaSublocale.openSub (gen p q)) =
      ENNReal.ofReal ((q : ℝ) - (p : ℝ)) := by
  rw [SigmaValuation.outerSub_openSub, lebesgue_gen]

end Reals
