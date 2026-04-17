/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LocaleLean.Reals.Lebesgue
import LocaleLean.Random

/-!
# Pointlessness of `Ran(λ)` on `Reals` (Lebesgue analogue of Example 6.5)

For the bounded Lebesgue σ-valuation `lebesgueIoo p q` on `Reals` (a finite
σ-valuation since `(lebesgueIoo p q) ⊤ = ofReal (q - p)`), the random
σ-sublocale `Ran(lebesgueIoo p q)` contains no spatial point.

The proof mirrors `CantorRandom.ran_has_no_points`:
- For any `x : ℝ`, the open complement of `{x}` in `ℝ` has full Lebesgue
  measure within any bounded interval (singletons are Lebesgue-null).
- Pulled back along the spatiality iso, the corresponding `Reals`-element
  `openComplReal x := ofOpen (openCompl x)` has full `lebesgueIoo p q`
  measure.
- So `Ran(lebesgueIoo p q) ≤ openSub (openComplReal x)`, which identifies
  `⊤` with `openComplReal x` in the congruence.
- But `pointOfReal x` evaluates `⊤` to `True` and `openComplReal x` to
  `False` (since `x ∉ ℝ \ {x}`), so it cannot respect the congruence.

This proof, like the Cantor case, **does not require fittedness** of `Reals`
(an open problem): the inequality `ran ≤ openSub W` follows directly from
`sInf_le` whenever `openSub W` has full measure.

## References

* [A. Simpson, *Measure, Randomness, and Sublocales*][simpson2011], Example 6.5
-/

universe u

open TopologicalSpace MeasureTheory SigmaCompleteLattice ENNReal
open SigmaSublocale SigmaValuation Random

namespace Reals

/-! ### Spatial points living in a sublocale of `Reals` -/

/-- A spatial point `f : Point Reals` *lives in* a σ-sublocale `Y` of `Reals`
if it respects the congruence: whenever `Y` identifies `U` and `V`, then
`f U ↔ f V`. -/
def PointLivesIn (f : Point Reals) (Y : SigmaSublocale Reals) : Prop :=
  ∀ U V : Reals, Y.rel U V → (f U ↔ f V)

/-! ### The open complement of a real, viewed in `Reals` -/

/-- The open `ℝ \ {x}` as an element of `Opens ℝ`. -/
noncomputable def openComplOpens (x : ℝ) : Opens ℝ :=
  ⟨{x}ᶜ, isOpen_compl_singleton⟩

@[simp] theorem openComplOpens_coe (x : ℝ) :
    (openComplOpens x : Set ℝ) = {x}ᶜ := rfl

/-- The open complement of `{x}` in `ℝ`, viewed as an element of `Reals` via
the spatialization iso. -/
noncomputable def openComplReal (x : ℝ) : Reals :=
  ofOpen (openComplOpens x)

@[simp] theorem toOpens_openComplReal (x : ℝ) :
    toOpens (openComplReal x) = openComplOpens x :=
  toOpens_ofOpen _

/-- `pointOfReal x` does not satisfy `openComplReal x` — a real number is not
in the complement of its own singleton. -/
theorem pointOfReal_not_openComplReal (x : ℝ) :
    ¬ pointOfReal x (openComplReal x) := by
  rw [pointOfReal_mem_iff, toOpens_openComplReal, openComplOpens_coe]
  exact fun h => h (Set.mem_singleton x)

/-! ### Full-measure of `openComplReal` for `lebesgueIoo` -/

/-- `lebesgue (openComplReal x) = ⊤`: the complement of a singleton has
infinite Lebesgue measure (it differs from all of ℝ by a Lebesgue-null set). -/
theorem lebesgue_openComplReal (x : ℝ) :
    lebesgue (openComplReal x) = ⊤ := by
  change volume ((toOpens (openComplReal x) : Opens ℝ) : Set ℝ) = ⊤
  rw [toOpens_openComplReal, openComplOpens_coe]
  -- volume {x}ᶜ = volume univ - volume {x} = ⊤ - 0 = ⊤
  have h := measure_add_measure_compl (μ := volume) (measurableSet_singleton x)
  rw [Real.volume_singleton, zero_add] at h
  rw [h, Real.volume_univ]

/-- `lebesgueIoo p q (openComplReal x) = ofReal (q - p)`: removing a single
point from `(p, q)` does not change its Lebesgue measure. -/
theorem lebesgueIoo_openComplReal (p q : ℚ) (x : ℝ) :
    lebesgueIoo p q (openComplReal x) = ENNReal.ofReal ((q : ℝ) - (p : ℝ)) := by
  change lebesgue (gen p q ⊓ openComplReal x) = _
  change volume ((toOpens (gen p q ⊓ openComplReal x) : Opens ℝ) : Set ℝ) = _
  rw [SigmaFrameHom.map_inf, toOpens_gen, toOpens_openComplReal, Opens.coe_inf,
      intervalOpens_coe, openComplOpens_coe]
  -- volume (Ioo p q ∩ {x}ᶜ) = volume (Ioo p q \ {x}) = volume (Ioo p q)
  rw [← Set.diff_eq, measure_diff_null Real.volume_singleton, Real.volume_Ioo]

/-- `openSub (openComplReal x)` has full `lebesgueIoo p q` measure. -/
theorem openSub_openComplReal_mem_fullMeasureSet (p q : ℚ) (x : ℝ) :
    openSub (openComplReal x) ∈ fullMeasureSet (lebesgueIoo p q) := by
  change outerSub (lebesgueIoo p q) (openSub (openComplReal x)) = (lebesgueIoo p q) ⊤
  rw [SigmaValuation.outerSub_openSub, lebesgueIoo_openComplReal, lebesgueIoo_top]

/-! ### `Ran(lebesgueIoo p q)` identifies `⊤` with `openComplReal x` -/

/-- `Ran(lebesgueIoo p q)` is below `openSub (openComplReal x)` since the
latter has full measure. Hence the congruence relation of `ran` identifies
`⊤` with `openComplReal x`. -/
theorem ran_lebesgueIoo_rel_top_openComplReal (p q : ℚ) (x : ℝ) :
    (ran (lebesgueIoo p q)).rel ⊤ (openComplReal x) := by
  have hle : ran (lebesgueIoo p q) ≤ openSub (openComplReal x) :=
    SigmaSublocale.sInf_le (openSub_openComplReal_mem_fullMeasureSet p q x)
  have : (openSub (openComplReal x)).rel ⊤ (openComplReal x) := by
    change ⊤ ⊓ openComplReal x = openComplReal x ⊓ openComplReal x
    rw [top_inf_eq, inf_idem]
  exact hle ⊤ (openComplReal x) this

/-! ### Pointlessness of `Ran(lebesgueIoo p q)` -/

/-- **Lebesgue analogue of Example 6.5**: no spatial point of `Reals` lives
in the random σ-sublocale of `lebesgueIoo p q`.

For any `x : ℝ`, `ran (lebesgueIoo p q)` identifies `⊤` with `openComplReal x`
(since the complement of `{x}` has full measure in any bounded interval).
But `pointOfReal x ⊤ = True` while `pointOfReal x (openComplReal x) = False`,
so no evaluation point respects the congruence. -/
theorem ran_lebesgueIoo_has_no_pointOfReal (p q : ℚ) (x : ℝ) :
    ¬ PointLivesIn (pointOfReal x) (ran (lebesgueIoo p q)) := by
  intro h
  apply pointOfReal_not_openComplReal x
  exact (h ⊤ (openComplReal x) (ran_lebesgueIoo_rel_top_openComplReal p q x)).mp
    (by rw [SigmaFrameHom.map_top]; trivial)

end Reals
