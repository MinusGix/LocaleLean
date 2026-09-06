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

No unconditional Cantor or Lebesgue specialization is added here. Existing
pointlessness results do not by themselves discharge the source fittedness
hypothesis. A concrete specialization must supply fittedness or prove constancy
on its random congruence by another route. The generic descent criterion makes
that alternative precise.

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
`sorryAx`. PROB-01D tracks discharging the hypotheses for a concrete random locale.
`Regularity.lean` documents a failed nucleus argument and leaves the correct
structural fittedness proof for future work; this is not a proof that fittedness
is false. Extension beyond simples remains PROB-01C and needs approximation or
completion: transporting existing simple functions does not show that every
simple function below a quotient function lifts to the source.
