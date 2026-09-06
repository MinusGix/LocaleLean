# LocaleLean

Locale theory in Lean 4 and mathlib, following Alex Simpson's *Measure,
Randomness, and Sublocales*, with further work on congruence frames, pointfree
reals, and integration.

## Build

The project pins Lean and mathlib to **v4.33.1**. With `elan` installed:

```sh
lake exe cache get
lake build
```

`lean-toolchain`, `lakefile.toml`, and `lake-manifest.json` record the compiler
and dependency versions. Update them together when migrating. `lake build`
checks every module under `LocaleLean/`, including files outside the root imports.

## Where to resume

- [Integration API guide](docs/INTEGRATION_API.md): choosing an integral and packaging nonnegative inputs.
- [FEATURE_TRACKER.md](FEATURE_TRACKER.md): living feature queue, dependencies, and architectural choices.
- [ROADMAP.md](ROADMAP.md): the broader mathematical development and open problems.
- [ROADMAP_INTEGRATION.md](ROADMAP_INTEGRATION.md): integration status and next steps.
- `LocaleLean/Integration/`: clopen elements, characteristic functions, and rational
  simple functions with disjoint partition normalization and coefficient comparison
  on common refinements. The nonnegative simple integral is representation-independent,
  additive, homogeneous for nonnegative rational scalars, and monotone in the
  analytic order. Analytic nonnegativity is equivalent to having a nonnegative
  representation. Simple functions form a sublattice of the analytic function
  lattice; positive parts, negative parts, and absolute values are nonnegative
  simple functions. Integration over opens uses restricted valuations; over clopens,
  it agrees with multiplication by the indicator and adds over disjoint regions.
  The indefinite simple integral is itself a σ-valuation, giving continuity from
  below and countable additivity over disjoint opens.
  Integrating against a simple density equals integrating the product; successive
  weightings multiply their densities.
  Signed simple integration uses a finite absolute-value integral, agrees with the
  nonnegative integral, is additive and homogeneous for all rational scalars, and
  respects the analytic order on integrable simple functions.
  Absolute-value and difference estimates control signed integrals; domination of
  absolute values preserves simple integrability.
  Signed restriction accepts integrability on the region, preserves the finite
  integral laws, and agrees with clopen indicator multiplication.
  [Cantor cylinder expectations](LocaleLean/Integration/Cantor.lean) connect this
  integral to fair coin flips: a rational payoff on the first `n` flips has
  expectation equal to the average over all bit patterns, the expected number of
  heads is `n / 2`, and a centered flip has expectation zero.
  Continuous functions and pointfree functions on opens now convert in both
  directions; evaluation preserves arithmetic and detects analytic order. Cantor
  payoffs evaluate to their table entries, with matching uniform error bounds.
  Every continuous Cantor function, including its pointfree representation, now
  admits uniform approximation by rational prefix payoffs. Their averages define
  continuous Cantor expectation, independently of the approximations chosen. This
  extends the simple integral, is real linear and monotone, and preserves uniform
  limits; table approximation errors bound the errors in their averages.
  On an arbitrary σ-frame, `lowerIntegral` takes the supremum of nonnegative
  simple integrals below the integrand. It is analytically monotone and agrees
  with the nonnegative simple integral, including infinite values. General
  approximation and convergence require additional hypotheses.
  For continuous Cantor functions and any finite Borel measure, comparison with
  mathlib now identifies the lower integral and supports monotone convergence,
  nonnegative additivity, an indefinite valuation, Fatou, signed integration and
  dominated convergence. See the [scope decision](docs/decisions/SPATIAL_CONVERGENCE.md):
  limits must belong to the continuous function class; arbitrary-locale convergence
  remains a separate branch.

- [Simple integral transport](LocaleLean/Integration/Pullback.lean): measure-preserving
  σ-frame maps preserve nonnegative and signed simple integrals and absolute
  integrability. The [random quotient specialization](LocaleLean/Integration/RandomQuotient.lean)
  requires a finite source valuation and a fitted source σ-frame.
- [Uniform-limit integration](LocaleLean/Integration/Uniform.lean): under probability
  valuations, analytic uniform simple approximations have a unique intrinsic integral
  limit, preserved by measure-preserving maps. [Continuous random Cantor expectations](LocaleLean/Integration/RandomCantorContinuous.lean)
  agree with their source expectations, with real linearity and finite-table error bounds.
- [Random Cantor expectations](LocaleLean/Integration/RandomCantor.lean): fittedness
  is proved from regularity and second countability. The random quotient carries
  a faithful probability valuation and preserves finite coin-flip payoff averages,
  expected heads counts and centered-flip expectations.
- [Random quotient valuation](LocaleLean/Measure/RandomQuotient.lean): for a finite
  valuation on a fitted σ-frame, the quotient carries a unique compatible
  valuation preserving total mass. It is faithful and remains a probability
  valuation when the original one is.

The source contains three existing `sorry` placeholders: unconditional
`pullback_sup`, `inf_completelyBelow_of_completelyBelow`, and complete regularity
of the cozero σ-frame. A successful build does not discharge these proof gaps.
