# Matching both intervals without matching the null region

Let $L$ be the sublocale lattice of the random coin and $p$ the
fair outer price. **There are nonempty null regions $B,C$ with
all the following properties.**

* Neither contains a nonempty exact exception.
* $[0,B]\cong[0,C]$ and $[B,1]\cong[C,1]$, preserving the price of
  every element in each interval.
* The orders of null supersets agree. So do the orders of exact
  null supersets.
* No automorphism of $L$ takes $B$ to $C$.

Moreover **every** order isomorphism of exact null supersets from
the $B$ side to the $C$ side extends uniquely to a coframe map of
$L$. **None** in the reverse direction extends to a coframe map.
The same holds for the orders of null supersets and for the full
upper intervals.

The two given isomorphisms of lower and upper intervals agree at
their common endpoint. This suffices for the order and prices on
all regions comparable with the base. The missing information
involves regions incomparable with that base.

The joint statement `twins` and its consequences are in
[BoundaryTwins](../LocaleLean/Integration/BoundaryTwins.lean).
For the forward implication use [the extension criterion](UPPER_EXTENSIONS.md).

## Separating an overlap

Take any regular $R$ with $B=R\wedge S\ne0$, where $S=\neg R$
and $\neg$ is least supplement. These are the carriers of
complementary events. Such boundaries exist by
[boundary generation](BOUNDARY_RECONSTRUCTION.md).
They are null and have no nonempty exact part.

Choose complementary $U,V$ of prices $p(R)$ and $p(S)$. We can
take $U$ open and clopen in the observed logic. The clopen cutting
theorem gives $U$ with the right price, and modularity gives the
price of $V$. There are isomorphisms
$$
 e:[0,R]\to[0,U],\qquad f:[0,S]\to[0,V]
$$
preserving every price. Indeed all four intervals are
[normalized copies of the coin](INTERVALS.md#exactly-the-copies-of-the-fair-coin-lattice).
Match copies with the same normalization.

Define
$$
   F(X)=e(X\wedge R)\vee f(X\wedge S),\qquad
   J(Z)=e^{-1}(Z\wedge U)\vee f^{-1}(Z\wedge V).
$$

Then $J\dashv F$ and $JF=1_L$. For the adjunction use $Z\le FJ(Z)$,
which follows by comparing each of its two disjoint pieces.
The equality $JF(X)=X$ uses $R\vee S=1$. Thus $F$ preserves all
meets and reflects order. It preserves bottom and finite joins by
distributivity. It also preserves every price, since the overlap
in the source is null. This supplies a proper price-preserving
coframe embedding.

An element $Z$ lies in the image precisely when the two pieces
agree on the old overlap,
$$
 e^{-1}(Z\wedge U)\wedge S=f^{-1}(Z\wedge V)\wedge R.
$$
For $Z\ge F(B)$ both sides equal $B$. Conversely if **every**
$Z\ge F(X)$ is in the image, take $Z=U\vee F(X)$. The left
side of the compatibility test is $B$, the right side $X\wedge B$,
so $B\le X$. This identifies the least base above which the
embedding is onto. In particular
$$
                F:[T,1]\ \cong\ [F(T),1]\qquad(B\le T).
$$

See [SeparateRegions](../LocaleLean/Integration/SeparateRegions.lean),
[SeparationMap](../LocaleLean/Integration/SeparationMap.lean),
[EquallyPricedSides](../LocaleLean/Integration/EquallyPricedSides.lean)
and [CoinSeparation](../LocaleLean/Integration/CoinSeparation.lean).

## What happened to the boundary?

Put $C=F(B)$. It contains no nonempty countable intersection of
regular regions. To see this, cut a putative intersection by $U$,
cutting every factor. Transport the resulting factors to $[0,R]$
using $e^{-1}$. In a regular lower interval the regular elements
are exactly the relative supplements, so they are preserved by
this transport. All resulting factors are regular in $L$ and
lie below $R$. Their intersection lies below $B$, hence below
$\neg R$. The [separation lemma](OVERLAP_HIERARCHY.md#the-binary-level)
forces it to vanish. Repeat on $V$.

Thus $C\in N_\omega$ whereas $B\notin N_2$, in the notation of
the [overlap hierarchy](OVERLAP_HIERARCHY.md). This order-theoretic
distinction forbids an ambient automorphism identifying them.
Since $C\in N_2$, it too has no nonempty exact part.

The cut and transport argument is in
[RegularIntervals](../LocaleLean/Integration/RegularIntervals.lean)
and [SeparateBoundaries](../LocaleLean/Integration/SeparateBoundaries.lean).
It uses no assertion that an arbitrary intersection commutes with
an arbitrary join.

## Why the inverse cannot lift

The obstruction applies to **every null $T$ containing $B$**,
including bases with many other boundaries. Suppose a coframe map
$G$ lifted the inverse isomorphism $[F(T),1]\to[T,1]$ even just
after projection, so that
$$
                         q_T G= (F|_{[T,1]})^{-1} q_{F(T)}.
$$
Then $q_T GF=q_T$. Since $T$ is rare, $q_T$ reflects order on
complemented elements. We have $GF=1_L$ first on these elements
and then on all regions by meets.

Such a retraction is impossible. For any regular $W$,
$\neg F(W)\le F(\neg W)$, so
$$
 W=\neg\neg W\le\neg G(\neg F(W))
           \le G(\neg\neg F(W))\le GF(W)=W .
$$
Thus regularizing both images of the two factors of $B$ gives a
binary regular intersection below $C$ mapping back to $B$. This
contradicts $C\in N_\omega$. The same retraction argument works
with any number of factors. See
[MeetRetractions](../LocaleLean/Integration/MeetRetractions.lean)
and [IncomingIsomorphisms](../LocaleLean/Integration/IncomingIsomorphisms.lean).

For $T=B$ there is a stronger conclusion. By the extension criterion
**any** forward interval isomorphism has a lift since $C\in N_2$.
If an inverse lift existed, composing them in both orders would
give identities by uniqueness. This contradicts the absence of an
ambient isomorphism. Passing through the two canonical superset
reconstructions proves the one-way statement for both null orders.

## Making the lower intervals agree

For any $B=R\wedge S$ as above, the lower interval under $F(B)$ is
$[0,B]\times[0,B]$. Indeed each of the two separated sides contains
one copy of $B$ with unrestricted independent subregions. The map
$F$ on $[0,B]$ is the diagonal. So it cannot itself give an
isomorphism of lower intervals when $B\ne0$.

To obtain the promised example, **choose $B$ before separating it**
by repeating a single nonempty boundary on countably many factors.
Partition the coin by the position of the first head. These
complemented regions cover top, and each of their lower intervals
is a copy of the whole lattice. Thus $L\cong L^{\mathbb N}$.
Supplements in the power are coordinatewise. The constant sequence
of boundaries therefore gives a boundary $B$ in $L$, and $[0,B]$
is a countable power. Separating even and odd coordinates identifies
it with its square. Perform the construction above for this $B$.
All lower prices vanish, while the upper prices match by construction.

See [LowerDuplication](../LocaleLean/Integration/LowerDuplication.lean)
and [RepeatedBoundary](../LocaleLean/Integration/RepeatedBoundary.lean).
The two interval identifications have different roles. Their failure
to extend jointly is precisely the assertion about the ambient order.
