# First approximation target: rational Cantor cylinder payoffs

Decision: ARCH-01, 2026-09-06. The concrete target is selected; the theorems below
are now implemented: APP-02A–C are complete.
[CantorApproximation.lean](../../LocaleLean/Integration/CantorApproximation.lean)
proves the ordinary approximation theorem and the analytic-order bound, including
a version for every pointfree function on Cantor opens.
See [the feature tracker](../../FEATURE_TRACKER.md) for implementation status.

## Target and exact scope

Let `K = ℕ → Bool` with its product topology. For every continuous function
`f : K → ℝ` and every real `ε > 0`, prove that there are a natural number `n`
and a rational table `q : (Fin n → Bool) → ℚ` such that

```text
∀ x : K, |f x - (q (fun i : Fin n => x i) : ℝ)| < ε.
```

This is uniform approximation: one prefix length and one table work for all
sequences simultaneously. All continuous real-valued functions on `K` are in
scope; compactness supplies boundedness, so no separate bound on `f` is required.
Coefficients may be negative. No computable choice of `n` or `q` is promised.

The existing pointfree table is `CantorSpace.prefixPayoff n q`. The milestone also
requires the corresponding pointfree theorem. Write `F` for the preimage-map
representation of `f`, and `P = prefixPayoff n q`. For every positive rational `r`,
prove the existence of `n, q` with

```text
Reals.C.AnLE' (Reals.C.abs (F - P)) (Reals.C.ofReal (r : ℝ)).
```

The ordinary theorem with tolerance `r / 2` is sufficient to obtain this weak
bound. Use the analytic order `AnLE'`, never the inherited order on σ-frame
homomorphisms. No norm or analytic supremum on `C (Opens K)` is assumed.

## Implementation order and acceptance criteria

### APP-02A: ordinary functions and pointfree functions

Introduce a reusable conversion from a continuous `f : α → ℝ` to
`C (Opens α)` by composing `Reals.toOpens` with the preimage map on opens.
Prove its generator and ray formulas: membership means `p < f x < q`,
`p < f x`, and `f x < q`, respectively.

Provide evaluation of `F : C (Opens α)` at `x` by composing with open-set
membership at `x`, then applying `Reals.realOfPoint`. Prove evaluation recovers
the generator/ray memberships, detects equality and `AnLE'`, and respects the
constants and arithmetic needed below. In particular, establish

```text
evaluate (prefixPayoff n q) x = (q (fun i : Fin n => x i) : ℝ).
```

This connects APP-01's pointfree payoff to the ordinary table in the target
statement. Merely constructing an unrelated ordinary step function is insufficient.
A full bundled equivalence or general integration comparison is optional.

Existing starting points: `Reals.toOpens` and `realsEquivOpens` in
`Reals/Spatiality.lean`, `pointOfReal_realOfPoint` and `pointEquivReal` in
`Reals/Point.lean`, and the ray formulas in `Reals/Continuous.lean`.
Implemented in [Reals/Evaluation.lean](../../LocaleLean/Reals/Evaluation.lean):
`ofContinuous`, `evaluate`, `continuous_evaluate`, both round trips,
`evaluate_ext`, `anLE'_iff_evaluate_le`, and arithmetic evaluation.
[Integration/Evaluation.lean](../../LocaleLean/Integration/Evaluation.lean) proves
`evaluate_char`, `evaluate_prefixPayoff`, and `prefixPayoff_error_iff`. The last
theorem directly translates an ordinary table error bound into the required
pointfree bound; it does not assert the existence of an approximating table.

### APP-02B: finite prefixes control oscillation

Prove that for continuous `f` and `δ > 0` there is `n` such that

```text
∀ x y : K, (∀ i : Fin n, x i = y i) → |f x - f y| < δ.
```

Use compactness and the basis of finite-coordinate cylinders: around each point
choose a cylinder where values differ from the center by less than `δ / 2`,
extract a finite subcover, and choose `n` larger than every coordinate mentioned.
Two sequences with the same prefix then lie in a common selected cylinder;
the triangle inequality gives the claim. Uniform continuity for the product
uniformity is an alternative proof if its library interface is simpler.

For each length-`n` word, extend it by `false` beyond the prefix and choose a
rational within `ε / 2` of `f` at that representative. Apply the oscillation
lemma with `δ = ε / 2` to obtain the ordinary target theorem. The empty prefix
(`n = 0`) must work without special nonemptiness assumptions.

### APP-02C: return the approximation to the integration API

Combine APP-02A and APP-02B to prove the pointfree `AnLE'` bound above, with
`prefixPayoff_isSimple` as its simplicity witness. Audit the final theorem for
`sorryAx` dependencies. APP-02 is complete only when both the ordinary and
pointfree statements are proved.

An optional sequence form chooses tolerances tending to zero and obtains a
uniformly convergent sequence of tables. This does not assert that the tables
increase, or that their prefix lengths increase. Those refinements need separate
arguments if a later theorem requires them.

## Why this is the first target

Prefix cylinders are complemented opens, cover Cantor space at each depth, and
become fine enough to capture continuous variation. APP-01 already proves their
probabilities and payoff expectations. This gives approximation an immediate
connection to the existing integral.

The same claim is false on arbitrary frames of opens: on a connected space,
clopen simple functions are constant and cannot uniformly approximate a
nonconstant continuous function. A general structural theorem remains APP-03.
This decision does not choose the measure/function duality in ARCH-02 or a
general function-limit construction in ARCH-03.

## Subsequent payoff: expectation by approximation

APP-04 is implemented in
[CantorExpectation.lean](../../LocaleLean/Integration/CantorExpectation.lean).
`continuousExpectation` is defined by a limit of simple expectations; every
uniform simple approximation converges to that same value. Completeness is
needed only in `ℝ` for this construction.

The key finite estimate is `abs_expectation_sub_le`: if two simple payoffs differ
by at most a real `r` everywhere, their expectations differ by at most `r`.
It follows directly from signed monotonicity, expectation of rational constants,
and density of the rationals. This makes approximating averages Cauchy and makes
the limit independent of all approximation choices.

The extension agrees with every existing rational simple expectation, preserves
constants and analytic order, and is linear over all real scalars. Real
homogeneity follows from additivity and continuity in the scalar, using boundedness
of continuous functions on compact Cantor space.

`tendsto_prefixPayoff_averages` gives the explicit table-average convergence law.
`continuousExpectation_prefixPayoff_error` bounds the error in an average by the
uniform error in the table. Uniform limits of continuous functions also preserve
expectation. These results do not establish monotone or dominated convergence
for more general integrands; comparison with mathlib's integral remains separate.
