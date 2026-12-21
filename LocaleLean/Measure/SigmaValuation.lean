/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LocaleLean.SigmaFrame
import Mathlib.Data.ENNReal.Operations
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Order.SupIndep
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Sigma-continuous valuations (measures on σ-complete lattices)

This file defines σ-continuous valuations following Simpson (MRS, Definition 2.1).
A *σ-valuation* (Simpson's "measure") on a σ-complete lattice `L` is a function
`μ : L → [0,∞]` that is:
- zero at bottom: `μ(⊥) = 0`
- monotone: `x ≤ y → μ(x) ≤ μ(y)`
- modular: `μ(x) + μ(y) = μ(x ⊔ y) + μ(x ⊓ y)`
- σ-continuous: `μ(σSup f) = ⨆ᵢ μ(f i)` for ascending families `f`

## Design notes

### Naming
Simpson calls these "measures" but notes they are traditionally "σ-continuous valuations".
We use `SigmaValuation` to avoid conflict with Mathlib's `MeasureTheory.Measure`.

### σ-continuity
Stated for ascending (monotone) families `f : ℕ → α`, not arbitrary families.
For non-ascending `f`, `μ(σSup f) = ⨆ᵢ μ(f i)` does NOT hold in general.

### Monotonicity
Modularity alone gives no comparison for `x ≤ y`. The σ-continuity
equation applied to `x, y, y, …` gives `μ(x) ≤ μ(y)`. We keep the explicit
monotonicity field to match Definition 2.1 and simplify use of the API.

### Typeclass pattern
Following Mathlib's `Measure` pattern:
- `SigmaValuation` — structure (the data)
- `IsFiniteValuation` — Prop-valued class (`μ(⊤) < ⊤`)
- `IsProbabilityValuation` — Prop-valued class (`μ(⊤) = 1`)

## Main definitions

* `SigmaValuation α` — σ-continuous modular valuation on a σ-complete lattice
* `IsFiniteValuation μ` — `μ(⊤) ≠ ⊤`
* `IsProbabilityValuation μ` — `μ(⊤) = 1`
* `SigmaValuation.StablySigmaContinuous μ` — `μ(x ⊓ σSup f) = ⨆ μ(x ⊓ f i)` (Def 2.7)

## Main results

* `SigmaValuation.modular_sub` — Lemma 2.5: difference bound
* `SigmaValuation.modular_sub_double` — Lemma 2.6: double difference bound
* `SigmaValuation.stablySigmaContinuous_of_sigmaFrame` — Lemma 2.8
* `SigmaValuation.stablySigmaContinuous_of_finite` — Lemma 2.9

## References

* [A. Simpson, *Measure, Randomness, and Sublocales*][simpson2011], Section 2
-/

universe u

open SigmaCompleteLattice ENNReal

/-- A σ-continuous valuation on a σ-complete lattice (Simpson, MRS Definition 2.1).

This is a function `μ : α → ℝ≥0∞` that is zero at bottom, monotone, modular,
and σ-continuous (preserves suprema of ascending sequences). -/
structure SigmaValuation (α : Type u) [SigmaCompleteLattice α] where
  /-- The underlying function. -/
  toFun : α → ℝ≥0∞
  /-- `μ(⊥) = 0`. -/
  map_bot' : toFun ⊥ = 0
  /-- Monotonicity: `x ≤ y → μ(x) ≤ μ(y)`. -/
  monotone' : Monotone toFun
  /-- Modularity: `μ(x) + μ(y) = μ(x ⊔ y) + μ(x ⊓ y)`. -/
  modular' : ∀ x y, toFun x + toFun y = toFun (x ⊔ y) + toFun (x ⊓ y)
  /-- σ-continuity: `μ(σSup f) = ⨆ i, μ(f i)` for ascending `f`. -/
  σcontinuous' : ∀ f : ℕ → α, Monotone f → toFun (σSup f) = ⨆ i, toFun (f i)

namespace SigmaValuation

variable {α : Type u} [SigmaCompleteLattice α]

instance : FunLike (SigmaValuation α) α ℝ≥0∞ where
  coe := toFun
  coe_injective f g h := by
    obtain ⟨_, _, _, _, _⟩ := f
    obtain ⟨_, _, _, _, _⟩ := g
    congr

@[ext]
theorem ext {μ ν : SigmaValuation α} (h : ∀ x, μ x = ν x) : μ = ν :=
  DFunLike.ext μ ν h

@[simp] theorem map_bot (μ : SigmaValuation α) : μ ⊥ = 0 := μ.map_bot'

theorem mono (μ : SigmaValuation α) : Monotone μ := μ.monotone'

theorem modular (μ : SigmaValuation α) (x y : α) :
    μ x + μ y = μ (x ⊔ y) + μ (x ⊓ y) :=
  μ.modular' x y

theorem σcontinuous (μ : SigmaValuation α) {f : ℕ → α} (hf : Monotone f) :
    μ (σSup f) = ⨆ i, μ (f i) :=
  μ.σcontinuous' f hf

/-! ### Basic consequences -/

theorem le_map_top (μ : SigmaValuation α) (x : α) : μ x ≤ μ ⊤ :=
  μ.mono le_top

theorem map_sup (μ : SigmaValuation α) (x y : α) :
    μ (x ⊔ y) ≤ μ x + μ y := by
  rw [μ.modular x y]
  exact le_add_right le_rfl

theorem map_sup_add_map_inf (μ : SigmaValuation α) (x y : α) :
    μ (x ⊔ y) + μ (x ⊓ y) = μ x + μ y :=
  (μ.modular x y).symm

/-- Modularity with `x ≤ y` gives `μ(x) + μ(y) = μ(y) + μ(x)` — but also
`μ(x ⊔ y) = μ(y)` and `μ(x ⊓ y) = μ(x)`, so we get a useful subtraction form. -/
theorem modular_of_le (μ : SigmaValuation α) {x y : α} (h : x ≤ y) :
    μ x + μ y = μ y + μ x := by
  have h1 : x ⊔ y = y := sup_eq_right.mpr h
  have h2 : x ⊓ y = x := inf_eq_left.mpr h
  rw [μ.modular x y, h1, h2, add_comm]

/-! ## Finite and probability valuations -/

/-- A σ-valuation is *finite* if `μ(⊤) < ⊤` (equivalently, `μ(⊤) ≠ ⊤`). -/
class IsFiniteValuation (μ : SigmaValuation α) : Prop where
  measure_top_lt_top : μ ⊤ ≠ ⊤

/-- A σ-valuation is a *probability valuation* if `μ(⊤) = 1`. -/
class IsProbabilityValuation (μ : SigmaValuation α) : Prop where
  measure_top : μ ⊤ = 1

instance (μ : SigmaValuation α) [IsProbabilityValuation μ] : IsFiniteValuation μ where
  measure_top_lt_top := by rw [IsProbabilityValuation.measure_top]; exact one_ne_top

theorem measure_ne_top (μ : SigmaValuation α) [IsFiniteValuation μ] (x : α) :
    μ x ≠ ⊤ :=
  ne_top_of_le_ne_top IsFiniteValuation.measure_top_lt_top (μ.le_map_top x)

theorem measure_lt_top (μ : SigmaValuation α) [IsFiniteValuation μ] (x : α) :
    μ x < ⊤ :=
  lt_top_iff_ne_top.mpr (μ.measure_ne_top x)

/-- A σ-valuation is *σ-finite* (Simpson, Def 2.1) if there exists an ascending sequence
`(u_i)` with `σSup u = ⊤` and `μ(u_i) < ⊤` for every `i`.

Note: Simpson's conditions in Lemma 2.10 imply σ-finiteness. -/
class IsSigmaFiniteValuation (μ : SigmaValuation α) : Prop where
  /-- An ascending cover with finite measures. -/
  exists_cover : ∃ u : ℕ → α, Monotone u ∧ σSup u = ⊤ ∧ ∀ i, μ (u i) ≠ ⊤

instance (μ : SigmaValuation α) [IsFiniteValuation μ] : IsSigmaFiniteValuation μ where
  exists_cover := ⟨fun _ => ⊤, monotone_const, σSup_const ⊤,
    fun _ => IsFiniteValuation.measure_top_lt_top⟩

/-! ## Lemma 2.5: Monotone difference bound

Simpson's Lemma 2.5: If `y' ≤ y` and `μ(y') < ⊤`, then
  `μ(x ⊓ y) - μ(x ⊓ y') ≤ μ(y) - μ(y')`

The proof uses modularity to get:
  `μ(y') + μ(x ⊓ y) = μ(y' ⊔ (x ⊓ y)) + μ(y' ⊓ x ⊓ y)`

Since `y' ≤ y`, we have `y' ⊔ (x ⊓ y) ≤ y` (by `sup_le` with `y' ≤ y` and `x ⊓ y ≤ y`),
and `y' ⊓ x ⊓ y = x ⊓ y'` (since `y' ≤ y`). So:
  `μ(y') + μ(x ⊓ y) ≤ μ(y) + μ(x ⊓ y')`

Rearranging (valid because `μ(y')` and `μ(x ⊓ y')` are finite):
  `μ(x ⊓ y) - μ(x ⊓ y') ≤ μ(y) - μ(y')`
-/

theorem modular_sub (μ : SigmaValuation α) {x y y' : α}
    (hy : y' ≤ y) (hy'_fin : μ y' < ⊤) :
    μ (x ⊓ y) - μ (x ⊓ y') ≤ μ y - μ y' := by
  -- From modularity: μ(y') + μ(x ⊓ y) = μ(y' ⊔ (x ⊓ y)) + μ(y' ⊓ (x ⊓ y))
  have hmod := μ.modular y' (x ⊓ y)
  -- y' ⊔ (x ⊓ y) ≤ y
  have h_sup_le : y' ⊔ (x ⊓ y) ≤ y := sup_le hy inf_le_right
  -- y' ⊓ (x ⊓ y) = x ⊓ y' (since y' ≤ y, y' ⊓ y = y')
  have h_inf_eq : y' ⊓ (x ⊓ y) = x ⊓ y' := by
    rw [← inf_assoc, inf_comm y' x, inf_assoc, inf_eq_left.mpr hy]
  -- So μ(y') + μ(x ⊓ y) ≤ μ(y) + μ(x ⊓ y')
  have key : μ y' + μ (x ⊓ y) ≤ μ y + μ (x ⊓ y') := by
    rw [hmod, h_inf_eq]
    exact add_le_add (μ.mono h_sup_le) le_rfl
  have hy'_ne : μ y' ≠ ⊤ := hy'_fin.ne
  have hy'_le_y : μ y' ≤ μ y := μ.mono hy
  -- Suffices: μ(x ⊓ y) ≤ (μ y - μ y') + μ(x ⊓ y')
  rw [tsub_le_iff_right]
  -- From key: μ(x ⊓ y) ≤ μ y + μ(x ⊓ y') - μ y'
  have h1 : μ (x ⊓ y) ≤ μ y + μ (x ⊓ y') - μ y' :=
    ENNReal.le_sub_of_add_le_left hy'_ne key
  -- (μ y - μ y') + μ(x ⊓ y') = μ y + μ(x ⊓ y') - μ y'
  rw [ENNReal.sub_add_eq_add_sub hy'_le_y hy'_ne]
  exact h1

/-- Symmetric version of Lemma 2.5: `μ(x ⊓ y) - μ(x' ⊓ y) ≤ μ(x) - μ(x')`
when `x' ≤ x` and `μ(x') < ⊤`. -/
theorem modular_sub_left (μ : SigmaValuation α) {x x' y : α}
    (hx : x' ≤ x) (hx'_fin : μ x' < ⊤) :
    μ (x ⊓ y) - μ (x' ⊓ y) ≤ μ x - μ x' := by
  rw [inf_comm x y, inf_comm x' y]
  exact μ.modular_sub hx hx'_fin

/-! ## Lemma 2.6: Double difference bound

Simpson's Lemma 2.6: If `x' ≤ x`, `y' ≤ y`, `μ(x') < ⊤`, and `μ(x ⊓ y') < ⊤`, then:
  `μ(x ⊓ y) - μ(x ⊓ y') ≤ μ(x' ⊓ y) - μ(x' ⊓ y') + μ(x) - μ(x')`

Our version is stronger than Simpson's: we only require `x' ≤ x` and `μ(x') < ⊤`.
The hypotheses `y' ≤ y` and `μ(x ⊓ y') < ⊤` are not needed — without them, the LHS
may truncate to 0 (making the inequality vacuously true), but the bound is still valid.
When `y' ≤ y`, the LHS is non-truncated since `x ⊓ y' ≤ x ⊓ y` gives
`μ(x ⊓ y') ≤ μ(x ⊓ y)` — see `modular_sub_double_of_le` for this specialization.
-/

theorem modular_sub_double (μ : SigmaValuation α) {x x' y y' : α}
    (hx : x' ≤ x) (hx'_fin : μ x' < ⊤) :
    μ (x ⊓ y) - μ (x ⊓ y') ≤ μ (x' ⊓ y) - μ (x' ⊓ y') + (μ x - μ x') := by
  have hx'y'_le : μ (x' ⊓ y') ≤ μ (x ⊓ y') :=
    μ.mono (inf_le_inf_right y' hx)
  calc μ (x ⊓ y) - μ (x ⊓ y')
      ≤ μ (x ⊓ y) - μ (x' ⊓ y') := tsub_le_tsub_left hx'y'_le _
    _ ≤ μ (x' ⊓ y) - μ (x' ⊓ y') + (μ x - μ x') := by
        have h_le : μ (x ⊓ y) ≤ μ (x' ⊓ y) + (μ x - μ x') :=
          tsub_le_iff_left.mp (μ.modular_sub_left hx hx'_fin)
        calc μ (x ⊓ y) - μ (x' ⊓ y')
            ≤ μ (x' ⊓ y) + (μ x - μ x') - μ (x' ⊓ y') := tsub_le_tsub_right h_le _
          _ ≤ μ (x' ⊓ y) - μ (x' ⊓ y') + (μ x - μ x') := add_tsub_le_tsub_add

/-- When `y' ≤ y`, the LHS of `modular_sub_double` is non-truncated:
`μ(x ⊓ y') ≤ μ(x ⊓ y)`, so the subtraction computes a genuine difference. -/
theorem inf_mono_right (μ : SigmaValuation α) {x y y' : α}
    (hy : y' ≤ y) : μ (x ⊓ y') ≤ μ (x ⊓ y) :=
  μ.mono (inf_le_inf_left x hy)

/-! ## Stable σ-continuity (Definition 2.7) -/

/-- A σ-valuation is *stably σ-continuous* (Simpson, Def 2.7) if for all `x` and
ascending `f`:
  `μ(x ⊓ σSup f) = ⨆ i, μ(x ⊓ f i)`

This says σ-continuity is "stable under meets". -/
def StablySigmaContinuous (μ : SigmaValuation α) : Prop :=
  ∀ (x : α) (f : ℕ → α), Monotone f → μ (x ⊓ σSup f) = ⨆ i, μ (x ⊓ f i)

/-! ### Lemma 2.8: σ-frames give stable σ-continuity for free -/

private theorem _root_.Monotone.const_inf_left {f : ℕ → α} (hf : Monotone f) (x : α) :
    Monotone (fun i => x ⊓ f i) :=
  fun _ _ h => inf_le_inf_left x (hf h)

/-- Any σ-valuation on a σ-frame is stably σ-continuous (Simpson, Lemma 2.8).
Proof: trivial from the σ-distributive law `x ⊓ σSup f = σSup (x ⊓ f ·)`. -/
theorem stablySigmaContinuous_of_sigmaFrame {α : Type u} [SigmaFrame α]
    (μ : SigmaValuation α) : StablySigmaContinuous μ := by
  intro x f hf
  rw [SigmaFrame.inf_σSup_eq x f]
  exact μ.σcontinuous (hf.const_inf_left x)

/-- Restrict a σ-valuation to an open: `μ.restrict a` is the σ-valuation
`b ↦ μ (a ⊓ b)`. The four axioms follow from finite distributivity (`inf_sup_left`)
and the σ-distributive law (`inf_σSup_eq`) in the ambient σ-frame. -/
def restrict {α : Type u} [SigmaFrame α] (μ : SigmaValuation α) (a : α) :
    SigmaValuation α where
  toFun b := μ (a ⊓ b)
  map_bot' := by rw [inf_bot_eq, μ.map_bot]
  monotone' _ _ h := μ.mono (inf_le_inf_left a h)
  modular' x y := by
    have h_sup : a ⊓ (x ⊔ y) = (a ⊓ x) ⊔ (a ⊓ y) := SigmaFrame.inf_sup_left a x y
    have h_inf : a ⊓ (x ⊓ y) = (a ⊓ x) ⊓ (a ⊓ y) := by grind
    rw [h_sup, h_inf]; exact μ.modular (a ⊓ x) (a ⊓ y)
  σcontinuous' f hf := by
    rw [SigmaFrame.inf_σSup_eq]
    exact μ.σcontinuous (hf.const_inf_left a)

@[simp] theorem restrict_apply {α : Type u} [SigmaFrame α]
    (μ : SigmaValuation α) (a b : α) : μ.restrict a b = μ (a ⊓ b) := rfl

/-- A restricted valuation is finite whenever the restricting open has finite
measure. -/
theorem restrict_isFiniteValuation {α : Type u} [SigmaFrame α]
    (μ : SigmaValuation α) (a : α) (h : μ a ≠ ⊤) :
    IsFiniteValuation (μ.restrict a) := by
  refine ⟨?_⟩
  change μ (a ⊓ ⊤) ≠ ⊤
  rw [inf_top_eq]; exact h

/-! ### Lemma 2.9: finite valuations are stably σ-continuous -/

/-- Stable σ-continuity when `μ(σSup f) < ⊤` — the core of Lemma 2.9. -/
theorem stablySigmaContinuous_of_finite_sup (μ : SigmaValuation α) {x : α}
    {f : ℕ → α} (hf : Monotone f) (hfin : μ (σSup f) ≠ ⊤) :
    μ (x ⊓ σSup f) = ⨆ i, μ (x ⊓ f i) := by
  apply le_antisymm
  · -- ≤ direction: use Lemma 2.5 and the fact that ⨅ n, (μ(⋁σ f) - μ(f n)) = 0
    -- For each n: μ(x ⊓ ⋁σ f) - μ(x ⊓ f n) ≤ μ(⋁σ f) - μ(f n)
    -- So: μ(x ⊓ ⋁σ f) - ⨆ n, μ(x ⊓ f n) ≤ μ(⋁σ f) - μ(f n)  for each n
    -- Taking iInf: ≤ ⨅ n, (μ(⋁σ f) - μ(f n)) = μ(⋁σ f) - ⨆ n, μ(f n) = 0
    have h_iSup_sub_zero : ⨅ n, (μ (σSup f) - μ (f n)) = 0 := by
      rw [← sub_iSup hfin, μ.σcontinuous hf, tsub_self]
    rw [← tsub_eq_zero_iff_le]
    apply le_antisymm _ (zero_le)
    calc μ (x ⊓ σSup f) - ⨆ n, μ (x ⊓ f n)
        ≤ ⨅ n, (μ (σSup f) - μ (f n)) := by
          apply le_iInf; intro n
          calc μ (x ⊓ σSup f) - ⨆ i, μ (x ⊓ f i)
              ≤ μ (x ⊓ σSup f) - μ (x ⊓ f n) :=
                tsub_le_tsub_left (le_iSup _ n) _
            _ ≤ μ (σSup f) - μ (f n) :=
                μ.modular_sub (le_σSup f n)
                  (lt_of_le_of_lt (μ.mono (le_σSup f n)) (lt_top_iff_ne_top.mpr hfin))
      _ = 0 := h_iSup_sub_zero
  · -- ≥ direction: monotonicity
    exact iSup_le fun n => μ.mono (inf_le_inf_left x (le_σSup f n))

/-- Any finite σ-valuation on a σ-complete lattice is stably σ-continuous
(Simpson, Lemma 2.9). -/
theorem stablySigmaContinuous_of_finite (μ : SigmaValuation α) [IsFiniteValuation μ] :
    StablySigmaContinuous μ :=
  fun _ _ hf => μ.stablySigmaContinuous_of_finite_sup hf (μ.measure_ne_top _)

/-! ### Lemma 2.10: general criterion for stable σ-continuity

Simpson's Lemma 2.10: If there exists an ascending chain `(u_i)` such that:
- (10) `μ(u_i) < ∞` for every `i`
- (11) `σSup (fun i => x ⊓ u i) = x` for every `x`
- (12) `u i ⊓ σSup f = σSup (fun j => u i ⊓ f j)` for ascending `f`

then `μ` is stably σ-continuous.

Conditions (10)–(12) imply σ-finiteness by taking `x = ⊤` in (11).
On a σ-frame, any σ-finite exhaustion satisfies (11) and (12).
On a general lattice σ-finiteness alone can fail to give stability.
See `TailOpens.counting_properties` in `Integration/TailExtensions.lean`.
-/

theorem stablySigmaContinuous_of_exhaustion (μ : SigmaValuation α)
    {u : ℕ → α} (hu_mono : Monotone u) (hu_fin : ∀ i, μ (u i) ≠ ⊤)
    (hu_cover : ∀ x, σSup (fun i => x ⊓ u i) = x)
    (hu_distrib : ∀ i, ∀ f : ℕ → α, Monotone f →
      u i ⊓ σSup f = σSup (fun j => u i ⊓ f j)) :
    StablySigmaContinuous μ := by
  intro x f hf
  -- Step 1: μ(x ⊓ ⋁σ f) = μ(⋁σ_j (u_j ⊓ x ⊓ ⋁σ f))  by (11)
  have cover_xf : σSup (fun j => (x ⊓ σSup f) ⊓ u j) = x ⊓ σSup f := hu_cover _
  conv_lhs => rw [← cover_xf]
  -- The family (x ⊓ ⋁σ f) ⊓ u_j is ascending in j
  have mono_uj_xf : Monotone (fun j => (x ⊓ σSup f) ⊓ u j) :=
    fun _ _ h => inf_le_inf_left _ (hu_mono h)
  -- Step 2: = ⨆_j μ((x ⊓ ⋁σ f) ⊓ u_j)  by σ-continuity
  rw [μ.σcontinuous mono_uj_xf]
  -- Define g j = u j ⊓ x, so (x ⊓ ⋁σ f) ⊓ u j = g j ⊓ ⋁σ f
  -- and the proof flows through cleanly
  -- Step 3: rewrite to use hu_distrib
  -- x ⊓ ⋁σ f ⊓ u j = u j ⊓ x ⊓ ⋁σ f = (by hu_distrib) u j ⊓ x ⊓ stuff
  -- Actually, let's just prove the key equality for each j:
  --   x ⊓ ⋁σ f ⊓ u j = x ⊓ ⋁σ (u j ⊓ f ·)
  have step3 : ∀ j, x ⊓ σSup f ⊓ u j = x ⊓ σSup (fun i => u j ⊓ f i) := by
    intro j; have := hu_distrib j f hf; grind
  simp_rw [step3]
  -- Now: ⨆_j μ(x ⊓ ⋁σ (u j ⊓ f ·)) = ⨆_i μ(x ⊓ f i)
  -- Step 4: apply stablySigmaContinuous_of_finite_sup for each j
  have mono_ujfi : ∀ j, Monotone (fun i => u j ⊓ f i) :=
    fun j => hf.const_inf_left (u j)
  have fin_j : ∀ j, μ (σSup (fun i => u j ⊓ f i)) ≠ ⊤ :=
    fun j => ne_top_of_le_ne_top (hu_fin j)
      (μ.mono (σSup_le _ _ (fun i => inf_le_left)))
  simp_rw [μ.stablySigmaContinuous_of_finite_sup (mono_ujfi _) (fin_j _)]
  -- Now: ⨆_j ⨆_i μ(x ⊓ (u j ⊓ f i)) = ⨆_i μ(x ⊓ f i)
  -- Step 5: swap sups
  rw [iSup_comm]
  -- Step 6: for each i, ⨆_j μ(x ⊓ (u j ⊓ f i)) = μ(x ⊓ f i) by σ-continuity + (11)
  congr 1; ext i
  have mono_xufi : Monotone (fun j => x ⊓ (u j ⊓ f i)) := by
    intro a b h; exact inf_le_inf_left x (inf_le_inf_right (f i) (hu_mono h))
  rw [← μ.σcontinuous mono_xufi]
  congr 1
  -- ⋁σ_j (x ⊓ (u j ⊓ f i)) = ⋁σ_j ((x ⊓ f i) ⊓ u j) = x ⊓ f i  by (11)
  have : (fun j => x ⊓ (u j ⊓ f i)) = (fun j => (x ⊓ f i) ⊓ u j) := by
    ext j; grind
  rw [this, hu_cover]

/-! ## Finite and countable additivity -/

/-- For disjoint elements, modularity gives additivity:
`μ(x ⊔ y) = μ(x) + μ(y)` when `x ⊓ y = ⊥`. -/
theorem map_sup_of_disjoint (μ : SigmaValuation α) {x y : α} (h : x ⊓ y = ⊥) :
    μ (x ⊔ y) = μ x + μ y := by
  have := μ.modular x y
  rw [h, μ.map_bot, add_zero] at this
  exact this.symm

theorem map_sup_of_Disjoint (μ : SigmaValuation α) {x y : α} (h : Disjoint x y) :
    μ (x ⊔ y) = μ x + μ y :=
  μ.map_sup_of_disjoint (disjoint_iff.mp h)

/-! ### Partial sups and σSup -/

/-- Partial sup of a family: `partialSup f n = (Finset.range n).sup f`.
`partialSup f 0 = ⊥`, `partialSup f (n+1) = f n ⊔ partialSup f n`. -/
def partialSup (f : ℕ → α) (n : ℕ) : α := (Finset.range n).sup f

@[simp] theorem partialSup_zero (f : ℕ → α) : partialSup f 0 = ⊥ := by
  simp [partialSup]

theorem partialSup_succ (f : ℕ → α) (n : ℕ) :
    partialSup f (n + 1) = f n ⊔ partialSup f n := by
  simp [partialSup, Finset.range_add_one, Finset.sup_insert]

theorem le_partialSup (f : ℕ → α) {i n : ℕ} (h : i < n) : f i ≤ partialSup f n :=
  Finset.le_sup (Finset.mem_range.mpr h)

theorem partialSup_mono (f : ℕ → α) : Monotone (partialSup f) :=
  fun _ _ h => Finset.sup_mono (Finset.range_mono h)

theorem partialSup_le_σSup (f : ℕ → α) (n : ℕ) : partialSup f n ≤ σSup f :=
  Finset.sup_le fun i _ => le_σSup f i

theorem σSup_eq_σSup_partialSup (f : ℕ → α) :
    σSup f = σSup (partialSup f) := by
  apply le_antisymm
  · exact σSup_le _ _ (fun i =>
      (le_partialSup f (Nat.lt_succ_of_le le_rfl)).trans (le_σSup (partialSup f) (i + 1)))
  · exact σSup_le _ _ (fun n => partialSup_le_σSup f n)

/-! ### Finite and countable additivity -/

/-- `f n` is disjoint from `(Finset.range n).sup f` when `f` is pairwise disjoint
in a σ-frame (which is a distributive lattice, giving `SupIndep`). -/
theorem disjoint_of_partialSup {α : Type u} [SigmaFrame α]
    {f : ℕ → α} (hd : ∀ i j, i ≠ j → Disjoint (f i) (f j))
    {k n : ℕ} (hk : n ≤ k) : Disjoint (f k) (partialSup f n) := by
  apply Finset.disjoint_sup_right.mpr
  intro i hi'
  exact hd k i (by have := Finset.mem_range.mp hi'; omega)

/-- Finite additivity: `μ(partialSup f n) = ∑ i ∈ range n, μ(f i)` for pairwise
disjoint `f` in a σ-frame. -/
theorem map_partialSup_eq_sum {α : Type u} [SigmaFrame α] (μ : SigmaValuation α)
    {f : ℕ → α} (hd : ∀ i j, i ≠ j → Disjoint (f i) (f j)) (n : ℕ) :
    μ (partialSup f n) = ∑ i ∈ Finset.range n, μ (f i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [partialSup_succ, μ.map_sup_of_Disjoint (disjoint_of_partialSup hd le_rfl)]
    rw [Finset.sum_range_succ, ih, add_comm]

/-- Countable additivity: `μ(σSup f) = ∑' i, μ(f i)` for pairwise disjoint `f`
on a σ-frame (Simpson, Prop 2.3). -/
theorem countably_additive {α : Type u} [SigmaFrame α] (μ : SigmaValuation α)
    {f : ℕ → α} (hd : ∀ i j, i ≠ j → Disjoint (f i) (f j)) :
    μ (σSup f) = ∑' i, μ (f i) := by
  rw [σSup_eq_σSup_partialSup f, μ.σcontinuous (partialSup_mono f)]
  rw [ENNReal.tsum_eq_iSup_nat]
  congr 1; ext n
  exact μ.map_partialSup_eq_sum hd n

/-! ## Continuity and cocontinuity (Definitions 2.11, 2.14)

These require a complete lattice (arbitrary joins/meets), not just σ-complete.
Simpson notes that continuity "will not play any independent role" in the paper,
but cocontinuity is central to the outer measure construction (Section 5).
-/

section CompleteLattice

variable {α : Type u} [CompleteLattice α]

/-- A σ-valuation on a complete lattice is *continuous* (Simpson, Def 2.11) if
for every directed set `D`, `μ(⋁D) = ⨆ x ∈ D, μ(x)`. -/
def IsContinuous (μ : SigmaValuation α) : Prop :=
  ∀ (D : Set α), DirectedOn (· ≤ ·) D → D.Nonempty →
    μ (sSup D) = ⨆ x ∈ D, μ x

/-- A σ-valuation on a complete lattice is *cocontinuous on* a filtered subset `C`
(Simpson, Def 2.14) if `μ(⋀C) = ⨅ x ∈ C, μ(x)`. -/
def IsCocontinuousOn (μ : SigmaValuation α) (C : Set α) : Prop :=
  μ (sInf C) = ⨅ x ∈ C, μ x

/-- A σ-valuation is *cocontinuous* if it is cocontinuous on every filtered subset. -/
def IsCocontinuous (μ : SigmaValuation α) : Prop :=
  ∀ (C : Set α), DirectedOn (· ≥ ·) C → C.Nonempty →
    IsCocontinuousOn μ C

/-- A σ-valuation is cocontinuous on filtered subsets *of finite measure*:
`C` is of finite measure if `∃ x ∈ C, μ(x) < ⊤` (equivalently, `⨅ x ∈ C, μ(x) < ⊤`).
This weaker condition suffices for the outer measure construction. -/
def IsCocontinuousOnFinite (μ : SigmaValuation α) : Prop :=
  ∀ (C : Set α), DirectedOn (· ≥ ·) C → C.Nonempty →
    (∃ x ∈ C, μ x < ⊤) → IsCocontinuousOn μ C

theorem IsCocontinuous.on_finite {μ : SigmaValuation α} (h : IsCocontinuous μ) :
    IsCocontinuousOnFinite μ :=
  fun C hdir hne _ => h C hdir hne

end CompleteLattice

end SigmaValuation

/-! ## Countable subcover property (Definition 2.12)

A σ-complete lattice has the *countable subcover property* if every subset `I`
has a countable subset `J ⊆ I` such that every element of `I` is below `⋁J`.

This is a lattice-level property, not a valuation property. Simpson notes
(Prop 2.13) that a σ-complete lattice with the countable subcover property
is automatically a complete lattice, and every measure on it is continuous.
-/

/-- A σ-complete lattice has the *countable subcover property* (Simpson, Def 2.12)
if for every subset `I`, there exists a countable family covering `I`.

This is data-carrying (not `Prop`): the subcover function is provided as data,
avoiding `Classical.choice` in the `sSup` construction. -/
class CountableSubcoverProperty (α : Type*) [SigmaCompleteLattice α] where
  /-- A countable subcover of `I`: each element is in `I` or is `⊥`. -/
  subcover : Set α → ℕ → α
  /-- Each subcover element belongs to `I` or is `⊥`. -/
  subcover_mem_or_bot : ∀ (I : Set α) (i : ℕ),
    subcover I i ∈ I ∨ subcover I i = ⊥
  /-- Every element of `I` is below `σSup` of the subcover. -/
  le_σSup_subcover : ∀ (I : Set α) (x : α),
    x ∈ I → x ≤ SigmaCompleteLattice.σSup (subcover I)

/-! ## Proposition 2.13: Countable subcover property gives completeness + continuity

**Prop 2.13(1)**: A σ-complete lattice with the countable subcover property is a complete lattice.
We define `sSup S = σSup f` where `f` is a countable subcover of `S`.

**Prop 2.13(2)**: Every measure on such a lattice is continuous.
The proof extracts an ascending sequence from any directed set that dominates
the countable subcover, then applies σ-continuity.
-/

namespace CountableSubcoverProperty

open SigmaCompleteLattice

variable {α : Type u} [SigmaCompleteLattice α] [CountableSubcoverProperty α]

/-- `sSup` via countable subcover: `sSup S = σSup (subcover S)`. -/
instance : SupSet α where
  sSup S := σSup (subcover S)

theorem sSup_def (S : Set α) : sSup S = σSup (subcover S) := rfl

/-- `sSup S` is the least upper bound of `S`. -/
theorem isLUB_sSup (S : Set α) : IsLUB S (sSup S) := by
  constructor
  · intro x hx; exact CountableSubcoverProperty.le_σSup_subcover S x hx
  · intro a ha; rw [sSup_def]
    exact σSup_le _ _ (fun i => by
      rcases CountableSubcoverProperty.subcover_mem_or_bot S i with h | h
      · exact ha h
      · rw [h]; exact bot_le)

/-- `sInf` via lower bounds: `sInf S = sSup (lowerBounds S)`. -/
instance : InfSet α where
  sInf S := sSup (lowerBounds S)

theorem sInf_def (S : Set α) : sInf S = sSup (lowerBounds S) := rfl

/-- A σ-complete lattice with the countable subcover property is a complete lattice
(Simpson, Prop 2.13.1).

This is a `def`, not an `instance`, to avoid a diamond: `CompleteLattice` has
`CompleteLattice.toSigmaCompleteLattice` which defines a *new* `σSup` via `iSup`,
conflicting with the original `SigmaCompleteLattice.σSup`. Use `letI` or `haveI`
when `CompleteLattice` is needed downstream. -/
def toCompleteLattice : CompleteLattice α where
  __ := ‹SigmaCompleteLattice α›
  sSup := sSup
  sInf := sInf
  isLUB_sSup s := isLUB_sSup s
  isGLB_sInf s := ⟨fun _ ha => (isLUB_sSup (lowerBounds s)).2 fun _ hb => hb ha,
    fun _ ha => (isLUB_sSup (lowerBounds s)).1 ha⟩

end CountableSubcoverProperty

/-! ### Prop 2.13(2): ascending sequence extraction from directed sets -/

section Directed

open SigmaCompleteLattice

variable {α : Type u} [SigmaCompleteLattice α]

/-- Given a directed nonempty set `D` and a sequence `f` with `f i ∈ D ∨ f i = ⊥`,
there exists an ascending sequence `g` in `D` dominating `f` pointwise.

This is the key extraction lemma for proving continuity from the countable
subcover property (Prop 2.13.2). -/
theorem DirectedOn.exists_ascending_dominating {D : Set α} (hD : DirectedOn (· ≤ ·) D)
    (hne : D.Nonempty) {f : ℕ → α} (hf : ∀ i, f i ∈ D ∨ f i = ⊥) :
    ∃ g : ℕ → α, Monotone g ∧ (∀ n, g n ∈ D) ∧ (∀ n, f n ≤ g n) := by
  -- Replace f by f' where f' i ∈ D always (replacing ⊥ with hne.some)
  classical
  let f' : ℕ → D := fun i =>
    if h : f i ∈ D then ⟨f i, h⟩ else ⟨hne.some, hne.some_mem⟩
  have hf'_le : ∀ i, f i ≤ (f' i : α) := fun i => by
    simp only [f']; split
    · exact le_refl _
    · rcases hf i with h | h
      · exact absurd h (by assumption)
      · rw [h]; exact bot_le
  -- Build ascending sequence carrying (value, membership_proof) via Nat.rec
  -- directed_choose: given two elements of D, pick an upper bound in D
  let directed_choose : D → D → D := fun ⟨a, ha⟩ ⟨b, hb⟩ =>
    ⟨(hD a ha b hb).choose, (hD a ha b hb).choose_spec.1⟩
  have dc_left : ∀ (a b : D), (a : α) ≤ directed_choose a b := fun ⟨a, ha⟩ ⟨b, hb⟩ =>
    (hD a ha b hb).choose_spec.2.1
  have dc_right : ∀ (a b : D), (b : α) ≤ directed_choose a b := fun ⟨a, ha⟩ ⟨b, hb⟩ =>
    (hD a ha b hb).choose_spec.2.2
  -- Build ascending sequence: g(n+1) = directed upper bound of g(n) and f'(n+1)
  let mkPair : ℕ → D :=
    Nat.rec (f' 0) (fun n gn => directed_choose gn (f' (n + 1)))
  let g : ℕ → α := fun n => (mkPair n).1
  have hg_mem : ∀ n, g n ∈ D := fun n => (mkPair n).2
  have hg_step : ∀ n, g n ≤ g (n + 1) := fun n => dc_left (mkPair n) (f' (n + 1))
  have hg_f' : ∀ n, (f' n : α) ≤ g n := by
    intro n; induction n with
    | zero => exact le_refl _
    | succ n _ => exact dc_right (mkPair n) (f' (n + 1))
  exact ⟨g,
    fun _ _ h => by induction h with
      | refl => exact le_refl _
      | step _ ih => exact ih.trans (hg_step _),
    hg_mem,
    fun n => (hf'_le n).trans (hg_f' n)⟩

end Directed

/-! ### Prop 2.13(2): every measure is continuous

We state this using the `SupSet` instance from `CountableSubcoverProperty`,
not through `CompleteLattice`, to avoid a diamond with `SigmaCompleteLattice`
(since `CompleteLattice.toSigmaCompleteLattice` creates a fresh `σSup`). -/

namespace SigmaValuation

open SigmaCompleteLattice

/-- Every σ-valuation on a σ-complete lattice with the countable subcover property
is continuous (Simpson, Prop 2.13.2): for directed `D`,
`μ(sSup D) = ⨆ x ∈ D, μ(x)`.

The proof extracts an ascending sequence from `D` dominating the countable
subcover, then applies σ-continuity. -/
theorem continuous_of_countableSubcover {α : Type u} [SigmaCompleteLattice α]
    [CountableSubcoverProperty α] (μ : SigmaValuation α)
    {D : Set α} (hdir : DirectedOn (· ≤ ·) D) (hne : D.Nonempty) :
    μ (sSup D) = ⨆ x ∈ D, μ x := by
  -- sSup D = σSup (subcover D) by definition
  change μ (σSup (CountableSubcoverProperty.subcover D)) = _
  apply le_antisymm
  · -- ≤ direction: extract ascending sequence in D
    obtain ⟨g, hg_mono, hg_mem, hg_le⟩ :=
      hdir.exists_ascending_dominating hne
        (CountableSubcoverProperty.subcover_mem_or_bot D)
    -- σSup g = σSup (subcover D) since g dominates subcover and both are bounded by D
    have hg_sup : σSup (CountableSubcoverProperty.subcover D) ≤ σSup g :=
      σSup_le_σSup hg_le
    calc μ (σSup (CountableSubcoverProperty.subcover D))
        ≤ μ (σSup g) := μ.mono hg_sup
      _ = ⨆ n, μ (g n) := μ.σcontinuous hg_mono
      _ ≤ ⨆ x ∈ D, μ x := iSup_le fun n => le_biSup (fun x => μ x) (hg_mem n)
  · -- ≥ direction: monotonicity (each x ∈ D is ≤ sSup D = σSup subcover)
    exact iSup₂_le fun x hx => μ.mono (CountableSubcoverProperty.le_σSup_subcover D x hx)

end SigmaValuation
