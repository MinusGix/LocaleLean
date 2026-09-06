# Valuation descent to the random quotient

Implemented 2026-09-06 as PROB-01A, extended by PROB-01B for simple integration.

## The general descent criterion

For a σ-sublocale/congruence `Y` on a σ-frame `α`, the quotient map is
`SigmaSublocale.Quotient.mkHom Y : α →σ Y.Quotient`.
[QuotientValuation.lean](../../LocaleLean/Measure/QuotientValuation.lean) proves that
a valuation `μ` descends exactly when

```text
∀ a b, Y.rel a b → μ a = μ b.
```

Under that condition, `SigmaValuation.descend μ Y hμ` is a valuation on the
quotient, evaluates to `μ a` on the class of `a`, and is uniquely determined by
that preservation property. It preserves total mass, finiteness and probability
normalization. The general construction does not require finiteness or fittedness.

The countable-continuity proof needs care: an increasing sequence of quotient
classes need not have increasing chosen representatives. Take finite joins of
representatives up to each index. Their classes are the original increasing
sequence, and the new representatives increase in the source σ-frame. This
allows the source valuation's countable continuity to prove quotient continuity.

Equality of values alone is not a general congruence criterion: equal-mass opens
can have different intersections. Constancy on the already specified congruence
is the condition needed for descent.

## Random specialization and exact hypotheses

[RandomQuotient.lean](../../LocaleLean/Measure/RandomQuotient.lean) assumes:

- `α` is a σ-frame;
- `μ : SigmaValuation α` is finite;
- `hfit : SigmaSublocale.IsFitted α`.

The existing `Random.ran_rel_iff` then identifies related opens by equality of
their measures with the measure of their intersection. In particular, related
opens have equal measure, so the general descent criterion applies.

`Random.quotientValuation μ hfit` has these proved properties:

- Its value on the quotient image of `a` is exactly `μ a`.
- Its total mass is `μ ⊤`; finite and probability instances transfer.
- It is faithful: comparable quotient opens of equal measure are equal.
- Its value is zero exactly at bottom.
- If `μ ⊤ ≠ 0`, the quotient is nontrivial.

These statements use no spatial points and require no fittedness proof for the
quotient itself. Their audited dependencies contain no `sorryAx`.

## Boundaries and next step

This constructs a valuation on the quotient σ-frame. It does not transport the
outer valuation on the coframe of sublocales to the order-dual function target;
ARCH-02 remains unresolved. It also does not prove that taking the random
sublocale of the quotient returns top without any additional hypotheses needed
for that statement.

The Cantor specialization is now unconditional (PROB-01D). Its fittedness comes
from regularity and second countability, via the structural criterion below.
A Lebesgue random-quotient integration interface has not yet been instantiated;
the full Lebesgue valuation is infinite, so the finite-source random construction
would first need a bounded restriction or a separate extension.

## Simple-integral preservation (PROB-01B)

[Pullback.lean](../../LocaleLean/Integration/Pullback.lean) works with any map
`h : X →σ Y` and valuations satisfying `∀ a, ν (h a) = μ a`. It transports
complemented cells and their complements, retaining the coefficients of each
simple expression. Characteristic functions commute with this transport.
Consequently the same finite weighted sum computes the integral on both sides.
No injectivity, surjectivity, or finite total mass is assumed.

Absolute values, positive parts and negative parts also commute with transport.
This proves preservation of absolute integrability and signed simple integrals.
The integrability equivalence assumes the original function is simple: simplicity
cannot in general be recovered from its image under a map that collapses cells.

[The random specialization](../../LocaleLean/Integration/RandomQuotient.lean)
uses the quotient valuation above, with its finite-source and fittedness
hypotheses. All three public specialization theorems are axiom-audited without
`sorryAx`. PROB-01C now extends this to uniform simple limits, as described below.
Transporting existing simple functions still does not show that every simple
function below a quotient function lifts to the source.

## Discharging fittedness and the Cantor example (PROB-01D)

[Fitted.lean](../../LocaleLean/Fitted.lean) proves
`isFitted_of_closedSub_eq_sInf`. Every relation imposed by a sublocale can be
encoded by a join of an open and a closed sublocale. If each closed sublocale
is a meet of open neighborhoods, the coframe law distributes that join over the
meet. Each resulting join of two open sublocales is open again. Thus open
neighborhoods determine every sublocale, which is fittedness.

[Regularity.lean](../../LocaleLean/Regularity.lean) already proved the closed
case for regular second-countable spaces; `RegularFitted.isFitted_opens` now
completes the argument. The earlier false nucleus lemma is retained only as a
historical explanation of why that route was rejected.

[RandomCantor.lean](../../LocaleLean/Integration/RandomCantor.lean) instantiates
this result for `ℕ → Bool`. It defines `randomMap`, `randomValuation` and
`randomExpectation`, proves faithfulness and nontriviality, and proves equality
with the original fair-coin simple expectation. Concrete consequences include
cylinder probabilities, the uniform average of any rational prefix payoff table,
expected heads count `n / 2`, and zero expectation for a centered flip.

The existing `ran_has_no_points` says no evaluation point of the original Cantor
space lives in this sublocale. That fact coexists with its nontrivial probability
valuation and the preserved expectations; it is not used to prove preservation.
The new fittedness and integration results are audited without `sorryAx`.

## Uniform-limit extension (PROB-01C)

The selected class is functions admitting analytic uniform approximations by
rational simples, under probability valuations. [Uniform.lean](../../LocaleLean/Integration/Uniform.lean)
defines this property intrinsically on any σ-frame. A rational uniform error
bounds the difference of simple integrals by the same amount. Consequently their
integrals are Cauchy and converge in ℝ. Comparing any two approximations through
their common target proves independence of the approximation sequence.

`uniformIntegral` chooses this unique limit. The domain transports through any
σ-frame map, and the integral transports through a measure-preserving map between
probability valuations. Thus the construction on the quotient does not depend on
choosing a source representative or on lifting arbitrary quotient simples.

[RandomCantorContinuous.lean](../../LocaleLean/Integration/RandomCantorContinuous.lean)
converts the existing spatial Cantor approximation into analytic uniform
approximation. Every continuous Cantor function transports into the uniform
integral's domain, and its quotient integral equals `continuousExpectation`.
All simple approximations on the quotient converge to this same answer; equality
of quotient functions implies equality of expectations. Constants, addition,
real scalar multiplication, and prefix-payoff error estimates are preserved.

All audited results avoid `sorryAx`. The scope does not assert that all continuous
functions on the quotient lift, nor that all quotient functions admit uniform
simple approximation. Comparison with the quotient nonnegative lower integral
is PROB-01E. Extension of this interface to non-probability finite valuations is
also separate; finite mass would scale the error bound.
