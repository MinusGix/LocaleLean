# One symmetry recovers the observable opens and the fair law

Take the order $Q$ of exactly isolable null exceptions of random fair
coins. Retain **one specified order automorphism** $s$, the action
of the bilateral shift. Index the coordinates by the integers, and
choose the direction sending the positive test at $i$ to the positive
test at $i+1$.

| Data retained | Determined by those data |
|---|---|
| $Q$ | All regions, all nulls and the class of finite laws |
| $(Q,s)$ | In addition, the actual observable family and the fair price of every region |
| $(Q,s,g)$ for the involution below | In addition, each individual coordinate and every region under these identifications |

Each step is necessary in the sense of the table. The [order by
itself](OBSERVABLE_RECOGNITION.md) leaves many choices of opens even
with all fair prices fixed. A single automorphism always has a
nontrivial centralizer in the automorphism group of $Q$. All the
positive conclusions and this last minimality claim are proved in
Lean. There is no claim that a symmetry playing the role of $s$ can
be picked canonically from the unmarked order.

## The order formula

Perform the [two completions](EXACT_RECONSTRUCTION.md)
$$ W=B(\operatorname{SigmaFilter}Q). $$
Here the filters are ordered by reverse inclusion, and $B$ means
lower sets closed under all joins bounded in the underlying order.
Transport $s$ through both constructions by direct image, giving $T$.

1. Consider every Boolean subalgebra $S$ of the complemented elements
   of $W$ for which both of the following hold.
   * For every sequence in $S$, its join **in $W$** has a complement
     in $W$. This join may lie outside $S$.
   * Every element of $S$ has a predecessor in $S$ under $T$.
2. Take the union of these subalgebras. This is exactly the family of
   observable clopens. Its countable joins in $W$ are exactly the
   observable opens.
3. Find a σ-valuation $\rho$ on the complete lattice $W$ with
   $\rho(1)=1$ and $\rho(Tx)=\rho(x)$ for every $x$. There is exactly
   one. It is the fair outer price on all regions.

The tests for opens and prices are independent. The first has no
price parameter and the last has no open parameter or additional
cocontinuity requirement. Both work for every nonzero power of the
shift on the coin lattice.

See [InvariantTests](../LocaleLean/Integration/InvariantTests.lean)
and [ExactSymmetries](../LocaleLean/Integration/ExactSymmetries.lean).
The main Lean results, in `CantorSpace.NullPieces.Coordinates`, are
[`step_opens`](../LocaleLean/Integration/ShiftRecognition.lean) and
[`exact_price` and `exact_price_unique`](../LocaleLean/Integration/ExactPair.lean).

## Why the test for opens works

A general criterion needs no coordinates. Suppose $X$ is countably
based, fitted, and admits some faithful finite law. Suppose $T$ is
induced by an automorphism $a$ of $X$ with
$$ a(v)\le v,\quad v\ne0 \quad\Longrightarrow\quad v=1. $$
For an algebra $S$ in step 1 the [common patch argument](LOCAL_CONTINUITY.md)
gives a greatest open $v$ on which all questions from $S$ become
observable. It is nonempty when $X$ is nontrivial. To see that the
price limit condition in that argument holds, take the ambient joins
of increasing sequences in $S$ and use σ-continuity of the outer
valuation.

For each $x\in S$ write $x=T(y)$ with $y\in S$. Then
$O_{a(v)}\wedge x=T(O_v\wedge y)$ is open. Maximality gives
$a(v)\le v$, hence $v=1$. Every test in $S$ and its complement are
open. Conversely the observable clopens themselves satisfy both
conditions. This proves the assertion about clopens. For a
clopen-generated logic it recovers all opens, in particular whenever
$X$ is regular under the hypotheses above.

This also shows that the recovered family contains **every** regular
presentation stable under the inverse action, regardless of its size.
Indeed the same maximal patch argument applies to all its opens at
once. Among regular presentations preserved in both directions the
recovered family is unique whenever the competing basis has size
[below the covering number of the meagre ideal](CATEGORY_SELECTION.md).
This includes every countably based presentation. The first inclusion
transfers the ergodicity condition to the second logic. Applying
recognition there gives equality. No independent law on that logic
is required.

See [ErgodicTests](../LocaleLean/Integration/ErgodicTests.lean),
[ErgodicRecognition](../LocaleLean/Integration/ErgodicRecognition.lean),
[InvariantPresentations](../LocaleLean/Integration/InvariantPresentations.lean)
and `unique_family` in
[ShiftEquivariance](../LocaleLean/Integration/ShiftEquivariance.lean)
for the countable case.

## Why the price is forced

The classical full shift admits many invariant Borel probabilities.
A probability on the **random** logic is more constrained. Its
[stream measure](STREAM_SYMMETRIES.md#finite-laws) is absolutely
continuous with respect to the fair law $m$. In particular a stationary
biased independent coin law does not qualify.

The Lean proof works internally. Given any finite law $\nu$ on the
random logic, approximate its density with respect to the fair law
by the conditional expectation on a sufficiently long prefix.
Consequently, for every $\epsilon>0$ there is a prefix length $n$
such that whenever two opens have the same fair mass inside each
length-$n$ cylinder, their $\nu$ prices differ by less than $\epsilon$.
The same $n$ works for all pairs.

If permutations preserving $\nu$ can move coordinate $i$ beyond every
prefix, compare an arbitrary open with its flip at $i$. Move both by
the same such permutation. The resulting flip preserves each prefix
cell, so the two original prices differ by less than any $\epsilon$.
This gives invariance under flipping $i$. With all coordinates mobile
we have invariance under all finite flips. Prefix cells of the same
length must then have equal prices, determining the law.

In fact, for a subgroup of coordinate permutations, **every orbit
infinite** is necessary and sufficient for a unique invariant
probability. If a finite orbit exists, let $A$ be the event of heads
throughout this orbit. The law
$$ \nu(U)=\frac{m(U)+m(U\wedge A)}{1+m(A)} $$
is a different faithful invariant probability. Every nonzero shift
power has infinite coordinate orbits. Restriction to opens followed
by [uniqueness of the extension](COUNTABLE_EXTENSION.md) gives the
claim on the entire lattice.

Finally $a(v)\le v$ implies equality by faithfulness and shift
invariance. Any nonempty proper invariant $v$ would support the same
tilt argument, contradicting uniqueness. This verifies the
ergodicity assumption used above.

See [CoinReindex](../LocaleLean/Integration/CoinReindex.lean),
[FiniteResolution](../LocaleLean/Integration/FiniteResolution.lean),
[MovingCoordinates](../LocaleLean/Integration/MovingCoordinates.lean),
[InvariantOrbit](../LocaleLean/Integration/InvariantOrbit.lean)
(`orbit_criterion`), [BilateralShift](../LocaleLean/Integration/BilateralShift.lean)
and [ShiftRecognition](../LocaleLean/Integration/ShiftRecognition.lean).

## Equivariant maps

If a coframe endomorphism $F$ intertwines two nonzero powers,
$T^rF=FT^t$, then $F$ is the pullback of a unique observable map and
preserves every fair region price. Invertibility of $F$ is unnecessary.
Observability uses the maximal patch and surjectivity on the incoming
tests. Pricing uses the invariant law induced by $U\mapsto m^*(F(O_U))$.
For order isomorphisms this works in both directions. In particular
every automorphism of $Q$ commuting with $s$ induces a measured
automorphism of the original observable logic.

See [EquivariantMaps](../LocaleLean/Integration/EquivariantMaps.lean)
and [ShiftEquivariance](../LocaleLean/Integration/ShiftEquivariance.lean).
The general observability theorem allows a regular target of arbitrary
size.

## How to pin down the coordinates

For the second automorphism $g$ use the involution complementing
every bit except coordinate zero when the bit at zero is positive.
Extend it to $W$ and find its [moved part](MOTION_RECONSTRUCTION.md#order-tests).
This is exactly the positive test at zero. Following its orbit under
$T$ in both directions gives the unique sequence of all positive bit
tests. Their complements, finite meets and countable joins generate
the observable opens. Fittedness recovers every region as the meet of
its open supersets.

Any symmetry commuting with both actions therefore fixes every
region. In contrast, a nonidentity automorphism commutes with itself,
and the identity commutes with every symmetry. Thus two named
automorphisms are optimal for this stronger, pointwise rigidity.

See [ObservedCoordinates](../LocaleLean/Integration/ObservedCoordinates.lean),
[TwoSymmetries](../LocaleLean/Integration/TwoSymmetries.lean) and
[ExactPair](../LocaleLean/Integration/ExactPair.lean)
(`exact_code`, `exact_rigid` and `one_not_rigid`).


## Two symmetries rule out larger competing logics too

Take **any** regular presentation of the coin lattice preserved by
both actions. It has a faithful finite law by transport from the coin.
The common patch theorem for the original coin implies that all
its opens are original opens. To prove equality we must still see
both values of each bit among the competing opens.

The [moved part](MOTION_RECONSTRUCTION.md#order-tests) of $g$ is
open in the competing logic because $g$ preserves its opens.
So the positive test $H_0$ belongs to the family. Invariance under
the shift in both directions gives every positive test $H_i$.
Complements in the region lattice need not be opens in the competing
family. Instead, use the identities
$$
  \bigvee_{i\in\mathbb Z}H_i=1,\qquad
  H_i\wedge g(H_i)=H_i\wedge\neg H_0\quad(i\ne 0).
$$
The first join is nonempty and shift invariant, hence top by
open ergodicity. Intersect it with $\neg H_0$, a complemented
region. The term at zero vanishes. The second identity now expresses
$\neg H_0$ as a countable join of competing opens. Translate again
and use the cylinder basis. This argument removes the size bound
entirely for the pair.

See [RecoverNegative](../LocaleLean/Integration/RecoverNegative.lean)
and [TwoInvariant](../LocaleLean/Integration/TwoInvariant.lean)
(`moved_in_presentation`, `unique_regular`). Whether invariance
under the shift alone forces equality at arbitrary weight is a
separate question from the explicit reconstruction formula above.
