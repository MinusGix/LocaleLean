# First convergence and signed-integration lane

Decision and implementation: 2026-09-06. This records the concrete scope used to
carry the tracker through GEN-05. See [the tracker](../../FEATURE_TRACKER.md) for
remaining general-locale work.

## Function class and limits (ARCH-03)

The base space is `K = ℕ → Bool`. Integrands are `Reals.C (Opens K)`, equivalently
ordinary continuous real-valued functions by the proved evaluation bridge.
The measure is any finite Borel measure on `K`, not only the fair-coin measure.
Compactness makes every such integrand integrable.

A sequence's limit is supplied as another member of this continuous function
class, with convergence of evaluated values almost everywhere. We do not
construct an analytic supremum from arbitrary frame-hom joins. A pointwise limit
that is discontinuous or infinite is outside this first lane. The limit values
of the lower integral itself remain in `ℝ≥0∞`.

This resolves ARCH-03 for the concrete lane. General pointfree limit construction
and extended-real function targets remain separate decisions.

## Comparison is the route to convergence

[CantorComparison.lean](../../LocaleLean/Integration/CantorComparison.lean) proves:

- Signed simple integration agrees with the ordinary Bochner integral of the
  evaluated function. The proof calculates both integrals on a finite clopen
  representation.
- Every nonnegative continuous Cantor function has nonnegative rational simple
  minorants converging uniformly to it. Shift a uniform prefix approximation
  downward, then take its positive part. These minorants need not increase.
- The lower integral equals the classical nonnegative Lebesgue integral and the
  real integral embedded in `ℝ≥0∞`, for any finite Borel measure.
- For fair coins, the earlier approximation-defined `continuousExpectation`
  equals the classical real integral. Thus APP-05 identifies the lower integral
  and continuous expectation on nonnegative functions.

The minorant comparison uses mathlib's dominated convergence theorem. Subsequent
spatial convergence results are therefore explicit transports of established
classical measure theory through this comparison, not an independent proof of
arbitrary-locale monotone convergence. There is no circular dependence: mathlib's
integral and convergence theorems do not depend on LocaleLean's lower integral.

## Implemented GEN-03–05 statements

[CantorConvergence.lean](../../LocaleLean/Integration/CantorConvergence.lean) provides:

| Milestone | Exact completed statement |
|---|---|
| GEN-03 | Nonnegative continuous integrands, increasing almost everywhere, converge in lower integral when their evaluated values converge almost everywhere to a supplied nonnegative continuous limit. Both the `Tendsto` and supremum-of-integrals formulations are proved. |
| GEN-04 | The lower integral is additive on nonnegative continuous integrands. Weighting the measure by the evaluated nonnegative integrand gives an indefinite valuation on opens. Its values agree with restricted lower integrals, including the existing valuation-restriction API; continuity from below in the region is explicit. |
| GEN-05A | Fatou's inequality: the lower integral of any nonnegative continuous function lying below the pointwise extended-nonnegative liminf almost everywhere is at most the liminf of the lower integrals. The liminf need not itself be continuous. |
| GEN-05B | The signed spatial integral is real linear, analytically monotone, agrees with the original signed simple integral, and equals the difference of the finite lower integrals of the positive and negative parts. |
| GEN-05C | Dominated convergence for continuous signed integrands and a supplied continuous limit, with almost-everywhere convergence and any real integrable dominating function. The dominating function need not be continuous. A corollary applies directly to `continuousExpectation`. |

No common domination is required for GEN-03 beyond its monotonicity and continuous
limit hypotheses. GEN-05C does require the stated integrable bound; pointwise
convergence alone is not asserted to preserve expectation.

## Remaining generalization choices

The general σ-frame `lowerIntegral` remains available, but these convergence and
additivity proofs are specific to the spatial Cantor model with finite measures.
The tracker retains separate general-locale rows for structural approximation,
function limits, nonnegative additivity, and signed convergence. In particular:

- APP-03 has not been discharged by the uniform Cantor minorants.
- The measure on sublocales and the dual function target still need ARCH-02.
- Arbitrary measurable or extended-real integrands are not represented by our
  current `C (Opens K)` type.
- Generalizing to other spaces or infinite measures needs additional hypotheses
  and comparison arguments; it is not supplied by renaming this lane.
