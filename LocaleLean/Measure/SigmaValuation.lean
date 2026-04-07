/-
Copyright (c) 2026 LocaleLean contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import LocaleLean.SigmaFrame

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
This is equivalent to stating it for `Chain α` (Mathlib's `ℕ →o α`), since
bundled vs unbundled monotone functions carry the same data.

### Monotonicity
Monotonicity does NOT follow from the other axioms. From modularity with `x ≤ y`:
`μ(x) + μ(y) = μ(x ⊔ y) + μ(x ⊓ y) = μ(y) + μ(x)`, which is just commutativity.
An independent axiom is needed.

### Typeclass pattern
Following Mathlib's `Measure` pattern:
- `SigmaValuation` — structure (the data)
- `IsFiniteValuation` — Prop-valued class (`μ(⊤) < ⊤`)
- `IsProbabilityValuation` — Prop-valued class (`μ(⊤) = 1`)
- `IsSigmaFiniteValuation` — Prop-valued class (σ-finite)

## References

* [A. Simpson, *Measure, Randomness, and Sublocales*][simpson2011], Definition 2.1
-/

-- This file is a design document for the next implementation session.
-- The actual definitions will go here.
-- See the module docstring above for the planned structure.
