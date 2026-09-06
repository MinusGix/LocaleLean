# Choosing an integration entry point

Use the narrowest interface matching the integrand and its hypotheses. The table
below names the preferred public entry points; the comparison lemmas preserve
access to existing definitions. No general-locale additivity or convergence is
implied by choosing an interface.

| Input and setting | Preferred entry point | Result and obligations |
|---|---|---|
| Analytically nonnegative pointfree real function, any σ-frame and valuation | `nonnegIntegral μ f`, with `f : NonnegFunction X` | `ℝ≥0∞`; nonnegativity is carried by the input. No finiteness assumption. This is the lower integral over nonnegative rational simple minorants. |
| Nonnegative rational simple function, explicit finite calculation | `simpleIntegral μ f hf` | `ℝ≥0∞`; `hf : IsNonnegSimple f`. Agreement with the bundled entry point is `nonnegIntegral_ofSimple`. |
| Signed rational simple function | `signedSimpleIntegral μ f hf` | `ℝ`; `hf : SimpleIntegrable μ f` guarantees finite absolute integral. On a finite valuation, `IsSimple.integrable` supplies this proof. |
| Continuous pointfree Cantor payoff under fair coins | `CantorSpace.continuousExpectation F` | `ℝ`; compactness supplies integrability. Real linearity, monotonicity and the stated spatial convergence laws are proved. |
| Continuous pointfree Cantor payoff under another finite Borel measure | `CantorSpace.spatialIntegral ν F` | `ℝ`; requires `IsFiniteMeasure ν`. This agrees with signed simple integration and uses the proved classical comparison. |

## Constructing the nonnegative input

Import [Nonnegative.lean](../LocaleLean/Integration/Nonnegative.lean).
`NonnegFunction X` contains the original function `toC : Reals.C X` and a proof
`nonneg : Reals.C.AnLE' 0 toC`. Comparisons between bundles use analytic order.

- `NonnegFunction.mk F hF` packages an existing function with its proof.
- `NonnegFunction.ofSimple hF` packages a nonnegative simple function.
- `NonnegFunction.char S` packages a clopen indicator.
- `NonnegFunction.ofReal r hr` packages a nonnegative real constant.
- `NonnegFunction.posPart F` and `NonnegFunction.abs F` explicitly change the
  function to its positive part or magnitude.
- `f.add g` preserves nonnegativity. This is a domain operation; it does not
  assert additivity of the lower integral on arbitrary σ-frames.

The zero function is bundled as `0`. Every bundled input has at least one
admissible simple minorant, namely zero. Its integral can still be zero for
substantive reasons, including an insufficient approximation family.

[NonnegativeCantor.lean](../LocaleLean/Integration/NonnegativeCantor.lean) additionally
provides `NonnegFunction.ofContinuous f hf hn` for an ordinary continuous function
on a topological space with a pointwise nonnegativity proof. In its Cantor
specialization, additivity and comparison need no separate positivity arguments.
The underlying functions are still finite real-valued; this bundle is not the
proposed lower-real function target.

## Compatibility and restriction

`nonnegIntegral_eq_lowerIntegral` and `nonnegIntegral_mk` identify the new front
end with `lowerIntegral`. `nonnegIntegral_ofSimple` and `nonnegIntegral_char`
recover the old simple and indicator formulas, including infinite integral values.
`nonnegIntegral_mono` and `nonnegIntegral_le_iff` give the order and bound APIs.

For Cantor functions and finite Borel measures:

- `nonnegIntegral_eq_lintegral` compares with the classical nonnegative integral.
- `nonnegIntegral_eq_continuousExpectation` specializes to fair coins.
- `nonnegIntegral_add` gives nonnegative additivity in this spatial setting.
- `integralValuation_eq_nonnegIntegral` identifies the indefinite valuation on
  an open `U` with `nonnegIntegral (μ.restrict U) f`.

For signed simples, use `signedSimpleIntegralOn`; its hypotheses can be local to
the region. For continuous signed Cantor functions, use the restricted finite
measure with `spatialIntegral`. Broader signed-locale region integration remains
outside this spatial interface.

## The old total definition remains available

`lowerIntegral μ F` accepts an unbundled function. If `F` is not analytically
nonnegative, its family of nonnegative simple minorants is empty and the value
is zero—even if some ordinary values of `F` are positive. It is not the integral
of the positive part and is not a signed integral.

Use the bundled front end for a nonnegative-integral request. Use the signed
interfaces for signed integration. If taking the positive part is intended,
write that transformation explicitly.

These conventions clarify the input domain; they do not solve the general
clopen-approximation obstruction. See [the tracker](../FEATURE_TRACKER.md) for
lower reals, completion, and general-locale integration plans, and the
[spatial scope decision](decisions/SPATIAL_CONVERGENCE.md) for current convergence
hypotheses.

## Transport through a measure-preserving map

Import `LocaleLean.Integration.Pullback`. For `h : X →σ Y`, source valuation `μ`
and target valuation `ν`, supply `hm : ∀ a, ν (h a) = μ a`.

- `IsSimple.pullback` and `IsNonnegSimple.pullback` transport the function class.
- `simpleIntegral_pullback` preserves nonnegative simple integrals, including infinity.
- `SimpleIntegrable.pullback` transfers absolute integrability.
- `simpleIntegrable_pullback_iff` gives equivalence when the source function is simple.
- `signedSimpleIntegral_pullback` preserves signed simple integrals.

These results do not require finite total mass. Import
`LocaleLean.Integration.RandomQuotient` for `Random.simpleIntegral_quotient`,
`Random.simpleIntegrable_quotient` and `Random.signedSimpleIntegral_quotient`.
Those generic specializations require a finite source valuation and an explicit
proof that the source σ-frame is fitted.

For Cantor space, import `LocaleLean.Integration.RandomCantor`: fittedness is
proved, and `CantorSpace.randomValuation` is a faithful probability valuation on
the nontrivial quotient. `randomExpectation_eq` identifies the transported signed
simple expectation with the original `expectation`; `random_simpleIntegral` gives
the nonnegative version. Use `randomExpectation_prefixPayoff` for finite rational
payoff tables, `randomExpectation_headsCount` for the expected number of heads,
and `randomExpectation_centered_flip` for a signed example.

## Uniform simple limits, including on the random quotient

Import `LocaleLean.Integration.Uniform`. For a probability valuation `μ`, use
`uniformIntegral μ F hF`, where `hF : UniformSimple F` supplies a sequence of
rational simple functions uniformly approximating `F` in the analytic order.
Here `LocaleLean.Integration.UniformlyApproximates` means that for every positive
rational error bound, the absolute difference is eventually below that constant.
It uses no spatial points; the older `CantorSpace.UniformlyApproximates` uses
ordinary values, with a conversion theorem in the continuous random interface.

- `tendsto_uniformIntegral` handles every analytic uniform simple approximation.
- `uniformIntegral_eq_simple` recovers the signed simple integral.
- `UniformSimple.pullback` transports the domain through any σ-frame map.
- `uniformIntegral_pullback` preserves the integral for measure-preserving maps
  between probability valuations.

Import `LocaleLean.Integration.RandomCantorContinuous` for
`CantorSpace.randomContinuousExpectation F`. This is the intrinsic uniform
integral of the transported quotient function. `randomContinuousExpectation_eq`
identifies it with `continuousExpectation F`, and
`randomContinuousExpectation_congr` shows that equality of quotient functions
suffices. `tendsto_quotient_simpleIntegrals` accepts arbitrary quotient simple
approximations, with no lifting hypothesis. Real linearity and certified prefix
payoff error bounds are also provided.

This domain is explicitly functions admitting uniform simple approximation. We
do not claim every quotient function belongs to it, or identify this integral
with `lowerIntegral` yet; the latter is PROB-01E. General finite-mass valuations
are not yet supported by this uniform interface.
