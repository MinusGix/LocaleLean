# Lifting maps of null supersets

Write $P(T)$ for the null regions containing $T$ in the random
fair-coin lattice $L$, $Q(T)$ for the exact null regions containing
$T$, and $M(T)=[T,1]$. Assume $p(T)=0$ for the fair outer price $p$.
An extension of a specified isomorphism agrees **on each given
region**. A coframe map preserves arbitrary meets and finite joins,
including top and bottom.

## Sharp criterion

The following conditions on $T$ are equivalent.

1. $T$ contains no nonempty intersection of two regular regions.
2. $T$ contains no nonempty whole event boundary.
3. For every null $A$, every isomorphism $Q(A)\to Q(T)$ extends
   uniquely to a coframe endomorphism of $L$.
4. The same statement holds with $P$ in place of $Q$.
5. The same statement holds with $M$ in place of $Q$.

For necessity it already suffices to require existence for the
price-preserving isomorphisms of the upper intervals. For sufficiency
the unique extension preserves the entire price function whenever
the given interval isomorphism preserves prices.

The direction is essential. If both bases satisfy the criterion, the
extension is an automorphism. If only the receiving base satisfies it,
there can be an extension in just one direction. The
[counterexample](BOUNDARY_TWINS.md) matches even the lower intervals.

These are `incoming_iff` in [IncomingIsomorphisms](../LocaleLean/Integration/IncomingIsomorphisms.lean),
`extension`, `null_criterion` and `exact_criterion` in
[ExtensionCriterion](../LocaleLean/Integration/ExtensionCriterion.lean)
and `preserves_price` in [MarkedExtensions](../LocaleLean/Integration/MarkedExtensions.lean).
The first two conditions agree by [binary decomposition](OVERLAP_HIERARCHY.md#the-binary-level).

## Three equivalent inputs

For **any** null $T$ the following two reconstructions are canonical.

$$
    Q(T)\ \xrightarrow{\ \sigma\text{-filters}\ }\ P(T)
      \ \xrightarrow{\ \text{bounded-join ideals}\ }\ M(T).
$$

Every isomorphism at one of the three levels determines a unique
one at each of the other two. An exact null superset is defined
using countably many open tests in the original logic. Equivalently
it is a null superset admitting countable meet witnesses in the
interval. In particular $Q(T)$ can omit the base.

The argument works between countably based, clopen-generated
pointless logics with faithful finite valuations. It uses the
[relative null theorem](RELATIVE_NULLS.md) with lower endpoint $T$
and upper endpoint top. See `ideals`, `filters` in
[NullSupersets](../LocaleLean/Integration/NullSupersets.lean) and
`nullIntervals`, `exactIntervals` in
[AboveSymmetries](../LocaleLean/Integration/AboveSymmetries.lean).

For $T$ satisfying the sharp criterion there is a third step.
Complete the complemented elements of $M(T)$ by partition ideals.
This recovers $L$. The greatest element evaluating to bottom in
$M(T)$ recovers $T$. See [dense reconstruction](DENSE_RECONSTRUCTION.md)
for the construction and `recover`, `mark` for its general form.
There are many other valid bases besides the smallest dense region.

## Which individual isomorphisms extend?

Write $q_T(x)=T\vee x$ with codomain $M(T)$. Mark in $M(T)$ the set
$$
       D_T=\{q_T(c): c\text{ complemented in }L\}.
$$
These are complemented in $M(T)$. Some complemented elements of the
interval can be absent from $D_T$. Let $e:M(A)\to M(T)$ be any order
isomorphism between upper intervals at null bases.

| Desired map | Exact condition |
|---|---|
| A coframe map $F$ with $q_T F=e q_A$ | $e[D_A]\subseteq D_T$ |
| A coframe map agreeing with $e$ on $M(A)$, when $T$ contains no nonzero exact part | $e[D_A]\subseteq D_T$ |
| An ambient order isomorphism agreeing with $e$ on $M(A)$ | $e[D_A]=D_T$ |

Each map in the table is unique when it exists. To apply a row to
the orders $P$ or $Q$, first take the canonical interval isomorphism.
The marks are extra information in the general case. They refer to
ambient **complemented regions**, which need not be observable opens.

Here is the underlying lifting theorem. Suppose $G:M\to K$ reflects
top and $H:L\to K$ is given, both coframe maps. Assume that
complemented supersets separate in $L$, meets equal to its bottom have
countable witnesses, and every Boolean partition sum in the
complemented order of $M$ is a genuine cover there. Then
$$
 \exists!\,F:L\to M\text{ a coframe map with }GF=H
 \iff
 \forall c\text{ complemented},\quad
       Hc=Gd\text{ for some complemented }d .
$$
These assumptions hold for the relevant source and receiving region
lattices. The conclusion requires no surjectivity of $G$.

Indeed $G$ reflects order on complemented elements by testing
against the complement across a join. Each $d$ is therefore unique
and the lifts give a bounded lattice homomorphism on complemented
elements. For a genuine countable disjoint partition, every subfamily
has a complemented sum in the source. Its complement is the meet
of the corresponding complements. Apply $H$ to this identity.
Reflection of order on complemented elements now gives the correct
least upper bound of the lifted subfamily in the complemented order
of $M$. Hence the lifted family passes the
[partition test](COMPLEMENTED_RECONSTRUCTION.md). Extend the map
by meets and use complemented separation again for uniqueness.
This is `through_iff` in
[LiftCoframeMaps](../LocaleLean/Integration/LiftCoframeMaps.lean).

Take $G=q_T$, $H=e q_A$. Rarity of $T$ is exactly reflection of top.
The lifted equation is precisely the first row. Equality of marks
allows the inverse isomorphism to lift too. Uniqueness makes these
lifts mutually inverse, and order isomorphisms matching the
projections take greatest members of fibres to greatest members.
See [UpperMapLifting](../LocaleLean/Integration/UpperMapLifting.lean)
and `marked_iff_isomorphism` in
[MarkedExtensions](../LocaleLean/Integration/MarkedExtensions.lean).

For the second row, suppose $c\ge A$ is complemented. Then $e(c)$
has countable meet witnesses, so is exact in the ambient lattice.
The projection equation gives $e(c)=T\vee F(c)$. Its cut by the
complement of $F(c)$ is an exact region below $T$, hence vanishes.
Thus $e(c)=F(c)$. Take meets of all such $c$ above a given region
to conclude. Conversely agreement on the interval gives $F(A)=T$
and hence the equation. See
[UpperAgreement](../LocaleLean/Integration/UpperAgreement.lean).

## Verification on the smaller inputs

One issue remains. The canonical interval isomorphism is defined
using joins of nulls. A prospective coframe extension need not
preserve those joins. Why does agreement on the given nulls suffice?

First, every null superset of $A$ is a meet of exact null supersets.
Take a null exact envelope and cut it by the complemented supersets
of the original region. Both the coframe map and the interval
isomorphism preserve this nonempty meet. Thus agreement on $Q(A)$
forces agreement on $P(A)$, including $F(A)=T$.

For $x\ge A$, null generation in the target gives $e(x)\le F(x)$.
In detail, for any null $N\le e(x)$ apply the agreement to
$e^{-1}(T\vee N)$. To reverse the inequality take a complemented
$C\ge e(x)$ and put $y=e^{-1}(T\vee C^c)$. Then $x\wedge y=A$ and
$$
    F(x)\wedge C^c\le F(x)\wedge F(y)=F(A)=T\le C .
$$
Thus $F(x)\le C$. Complemented separation finishes the proof.
This step is [UpperExtensionTests](../LocaleLean/Integration/UpperExtensionTests.lean).

Finally $D_T$ is the entire complemented order of $M(T)$ iff $T$
contains no nonempty boundary, by
[ComplementLifting](../LocaleLean/Integration/ComplementLifting.lean).
This proves sufficiency. Adding a null summand preserves price, so
the commuting equation transfers price preservation in both
directions. For necessity a single nonempty boundary in $T$
gives a price-preserving isomorphism with no lift into $M(T)$,
by [separating the two sides](BOUNDARY_TWINS.md#why-the-inverse-cannot-lift).
