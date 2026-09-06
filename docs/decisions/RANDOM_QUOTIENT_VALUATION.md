# Valuation descent to the random quotient

Implemented 2026-09-06 as PROB-01A. This is the first step toward preserving
integration on random locales; integral preservation is still PROB-01B.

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

PROB-01B can now use the quotient map and its preservation-of-measure equation to
prove characteristic and rational-simple integral preservation. The signed
version must also transfer the finite-absolute-integral hypothesis. Extension
beyond simples remains a separate approximation or completion task.
