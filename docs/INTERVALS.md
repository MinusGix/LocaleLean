# Which intervals are region lattices?

Let $X$ be a σ-frame, $L=\mathcal S(X)$ its sublocale lattice in
inclusion order and $A\le B$ regions. The interval $[A,B]$ has
bottom $A$. Think of all parts of $A$ as erased and disregard what
happens outside $B$.

**A single countability test on the bottom decides whether the interval
is the region lattice of any σ-frame.** On the coin, a second test on
the co-Heyting difference decides whether a nontrivial interval is a
copy of the original measured example after normalization. Even
intervals failing the first test admit
[reconstruction by their zero increments](RELATIVE_NULLS.md).

## The presentation theorem

The following are equivalent.

1. $[A,B]\simeq\mathcal S(Y)$ for some σ-frame $Y$.
2. Whenever a nonempty family in the interval has meet $A$, a
   countable nonempty subfamily already has meet $A$.
3. There are complemented elements $c_i$ of $L$ such that
   $$A=B\wedge\bigwedge_{i\in\mathbb N}c_i.$$

Under fittedness of $X$ these say exactly that $A$ is relatively
$G_\delta$ in $B$. Equivalently $A=B\wedge G$ for a countable meet $G$
of ambient open sublocales. The theorem includes $A=B$. No valuation
or countable basis is assumed.

Every σ-frame has a Lindelöf congruence frame, giving 2 from 1 by
order duality. For 2 to 3, cut $B$ by all complemented supersets of
$A$. These cuts have meet $A$ because complemented supersets determine
every region. Apply 2 and enumerate the resulting countable family,
repeating entries if necessary. On a fitted σ-frame each complemented
region is $G_\delta$, and all opens are complemented.

### Constructing the receiving logic

Write $d_i$ for the complement of $c_i$. Separate according to the
first failed test,
$$
    e_i=d_i\wedge\bigwedge_{j<i} c_j,\qquad B_i=B\wedge e_i.
$$
Take the disjoint sum of the locales $B_i$. Its σ-frame of opens is
$Y=\prod_i\mathcal O(B_i)$. The homomorphism $b:X\to Y$ restricts an
observation to each $B_i$. Congruences on this countable product are
computed coordinatewise. For the converse direction in this assertion,
split two tuples into their single-coordinate contributions and apply
one countable join to reassemble them. Uncountable products require
separate justification.

The pullback $F=b^*$ on regions records $Z\wedge B_i$ in coordinate
$i$. It is onto. For a prescribed tuple of regions $Z_i\le B_i$ take
their ambient join. The cuts by $e_i$ are complemented, so they
preserve arbitrary joins and select the correct $Z_i$.

The key comparison is
$$
            FZ\le FW\quad\Longleftrightarrow\quad
            Z\wedge B\le A\vee W.                  \tag{1}
$$
For example, if $Z\wedge B\wedge e_i\le W$ for every $i$, induction gives
$Z\wedge B\le W\vee\bigwedge_{i<n}c_i$ for each $n$. Use the coframe
law to pass to the meet and then intersect with $B$. Conversely,
cut the right side of (1) by $e_i$. This proves that $F$ identifies
the target with $[A,B]$, via the projection
$$
                         Z\longmapsto A\vee(Z\wedge B).
$$
There is no step distributing a cut by arbitrary $B$ across a join.

The constructed logic inherits each of fittedness, a countable basis
and generation by clopens separately. See
[FirstFailure](../LocaleLean/Integration/FirstFailure.lean),
[IntervalProjection](../LocaleLean/Integration/IntervalProjection.lean),
[CountableSum](../LocaleLean/SigmaSublocale/CountableSum.lean),
[IntervalSlices](../LocaleLean/Integration/IntervalSlices.lean)
(`witness_iff_presentable`, `tests_iff_presentable`, `interval_iff_gdelta`)
and [SliceLogic](../LocaleLean/Integration/SliceLogic.lean) (`interval_logic`).

## Exactly the copies of the fair-coin lattice

From now on $X$ is the random coin logic, $\mu$ the fair law and
$L=\mathcal S(X)$. Write $\neg Z=\top\setminus Z$ for the co-Heyting
supplement. A region is regular when it equals its double supplement.
Then
$$
 [A,B]\simeq L\quad\Longleftrightarrow\quad
 A<B,\qquad A=B\wedge G\text{ for some }G_\delta\text{ region }G,
 \qquad B\le A\vee\neg\neg B.
$$
The last condition says exactly that $D=B\setminus A$ is regular.
Here $D$ is the **least** region with $B\le A\vee D$. Its intersection
with $A$ may be nonempty. In fact $D$ is the least region sent to top
by (1).

To see necessity, take the fair law on a copy. The
[criterion for faithful quotient laws](QUOTIENT_LAWS.md) forces $D$
to be regular. Conversely, the disjoint sum construction provides a
countably based, clopen-generated logic. A nonzero regular support
gives it a faithful probability by normalization. Its regions have
no atoms, as it receives a logic map from the random coin.
[Measured classification](COIN_LOGIC.md) now identifies it with
the random coin. More generally, any nontrivial interval of the coin
lattice having **any** presentation with a faithful finite law is a
copy. No regularity assumption on that presentation is needed.

The isomorphism can be realized by a σ-frame endomorphism $b$ of
$X$. Its pullback is onto and for every region $Z$
$$
      \mu^*(b^*Z)=\frac{\mu^*(D\wedge Z)}{\mu^*D}.
$$
For $A\le Z\le B$ this is the normalized increment
$$
             \frac{\mu^* Z-\mu^* A}{\mu^* B-\mu^* A}.
$$
Indeed $Z=A\vee(D\wedge Z)$, with overlap below the rare
$A\wedge\neg A$. Modularity gives the subtraction formula.
Regularity and $A<B$ ensure a strictly positive denominator.

See [IntervalSupport](../LocaleLean/Integration/IntervalSupport.lean),
[CoinQuotients](../LocaleLean/Integration/CoinQuotients.lean) and
[CoinIntervals](../LocaleLean/Integration/CoinIntervals.lean)
(`copy_iff_relative`, `copy_of_faithful`, `CopyInterval.realize` and
`CopyInterval.priced`).

## A test for a single exception by looking above it

For arbitrary $A$ on the coin, $[A,\top]\simeq L$ iff $A$ is a proper
$G_\delta$. For $p$ null, let $P$ denote the null order and $Q$ its
exact exceptions. The following are equivalent.

* $p\in Q$.
* The regions above $p$ form a copy of $L$.
* The nulls above $p$ form a copy of $P$.
* The nulls above $p$ are isomorphic to the null order of **some**
  σ-valuation on **some** σ-frame.

In the last condition the least element has countable meet witnesses.
For an upper cone of null pieces this forces $p$ itself to have
countable meet witnesses in $P$, equivalent to exactness. The passage
between the two orders uses co-Heyting difference to compare lower
bounds outside the cone. See
[WitnessRestriction](../LocaleLean/Integration/WitnessRestriction.lean)
and [PrincipalErasure](../LocaleLean/Integration/PrincipalErasure.lean).

For exact $p$ a single measure-preserving self-map works simultaneously
for $L,P,Q$. It takes the upper cone in each order isomorphically onto
the whole order and kills exactly $Z\le p$. The equality of prices
holds on **all** old regions. The map need not be invertible on all
regions. This is `erase_orders` in
[CoinErasure](../LocaleLean/Integration/CoinErasure.lean).

### Realizing the erasure by observations

There is a second proof using the act of making integrable observables
continuous. On a regular logic, adjoining any family of signed
integrable observations in this construction gives a regular logic.
A countable family preserves the countable basis. The proof takes
finite intersections of old basic opens and rational interval tests,
and uses interpolation on the real intervals. In particular, adjoining
a countable family on the coin gives another measured coin by
classification. See [RegularSubbasis](../LocaleLean/Integration/RegularSubbasis.lean),
[ConditioningBasis](../LocaleLean/Integration/ConditioningBasis.lean)
and [ObservedCoin](../LocaleLean/Integration/ObservedCoin.lean).

Choose decreasing opens $E_n$ with intersection $p$ and prices tending
to zero. Make the corresponding decisions. The intersection disappears
and no region outside the principal ideal of $p$ is killed. To check
surjectivity of pullback, first observe that any finite collection of
decisions gives a surjection on regions by repeated two-way splitting.
For any new open $V$, the region $O_V\vee b^*O_{E_n}$ already comes
from the first $n$ decisions, since later decisions are confined to
$E_n$. Take the meet over $n$ and use the coframe law. This puts
$O_V$ in the image, and fittedness then gives every region.
This is `nested_onto` in [OntoRegions](../LocaleLean/Integration/OntoRegions.lean)
and `erase` in [ObservedCoin](../LocaleLean/Integration/ObservedCoin.lean).
For the constraints on erasing many exceptions at once see
[faithful targets](FAITHFUL_OBSTRUCTION.md).
