# Recovering regions from the Boolean order of complemented regions

Let $L=\mathcal S(X)$ be the sublocale lattice of a countably based
σ-frame $X$. Keep just the order $C$ of **complemented elements of $L$**.
These include all open and all closed regions. The clopen opens of $X$
are a different, typically much smaller, collection.

**The order $C$ determines $L$ and every order isomorphism of such
orders extends uniquely.** No fittedness, valuation or designated
family of observations is needed.

## The order construction

A disjoint sequence $(c_i)$ in the Boolean algebra $C$ has a
*partition sum* $a$ when

1. $a$ is its supremum in $C$.
2. For each $S\subseteq\mathbb N$, the subfamily indexed by $S$
   has a supremum in $C$.

Take the lower subsets $I\subseteq C$ containing zero and closed under
these sums. They are ideals, as finite disjoint sums are allowed.
Order the result by **reverse inclusion**. This recovers $L$ by

$$
 A\longmapsto I_A=\{c:A\wedge c=0\},\qquad
 I\longmapsto\bigwedge_{c\in I}c^c.
$$

All instructions to construct the ordered set use $C$ alone. The
second formula identifies the constructed elements when an ambient
lattice is given.

## Why every subfamily matters

The relation one needs for a disjoint sequence is

$$
 a^c=\bigwedge_i c_i^c \quad\text{in }L. \tag{1}
$$

It says that *every* region missing all terms misses $a$. It implies
the supremum assertion inside $C$. It also forces the subjoins.
Indeed, for a set $S$ form

$$
 V=\bigwedge_{i\in S}c_i^c,\qquad
 U=a\wedge\bigwedge_{j\notin S}c_j^c.
$$

Their intersection is zero by (1). Each selected term lies below $U$,
so $U\vee c_i^c=1$ for $i\in S$. Since $L$ is a coframe,
$U\vee V=1$. Now $U$ belongs to $C$ and is the required subjoin.
This calculation works in any coframe.

For the converse use the following countability fact.

> Every nonzero region contains a nonzero $D$ and there are complemented
> $W_i$ such that for every $Y$, the condition $D\le Y$ is equivalent
> to $Y\wedge W_i\ne0$ for every $i$.

Take $D$ to be a principal clear region $D_u$, the least dense part of
the closed complement of $u$. These generate $L$. For each basis
element $b_i\nleq u$, take the part of $O(u\vee b_i)$ outside $O(u)$.
For the other indices use top. Meeting those regions says precisely
that no strict enlargement of $u$ is identified with $u$ by $Y$.
This is the [clear congruence formula](NULL_RECONSTRUCTION.md).

Suppose the supremum in $C$ is $a$, yet some nonzero part of $a$
misses every $c_i$. Choose $D$ and $W_i$ there. Each $W_i$ meets
infinitely many terms. Otherwise removing a finite prefix from $W_i$
would leave a complemented region missing all terms but still meeting
$D\le a$. Its complement would contradict leastness of $a$.

Split the indices into two colours, successively choosing two fresh
hits for each $W_i$, one of each colour. If the first colour had a
supremum $v$ in $C$, every term of the other colour would be below
$v^c$, by disjointness and leastness. Both $v$ and $v^c$ would meet
every $W_i$. This gives $D\le v\wedge v^c=0$, a contradiction.
Thus the missing part forces a missing subjoin.

The obstruction actually occurs. Whenever complemented elements have
the countable chain condition, a nonempty rare part admits a disjoint
sequence missing it with Boolean supremum top. Take a countable family
of complemented regions disjoint from the rare part with join top,
then remove the earlier terms from successive terms. The Boolean
supremum remains top. The argument above gives a missing subjoin.
For fair coins one can take the smallest dense sublocale as the rare
part. In particular, closing under **every** existing Boolean supremum
would lose information.

## Why the ideals are exactly the traces

Every sublocale is a meet of complemented ones. Principal congruences
suffice. Hence the traces distinguish regions. For the converse put
$A=\bigwedge_{c\in I}c^c$ and suppose $A\le b^c$. The meet of the
regions $b\wedge c^c$ for $c\in I$ is zero. In every σ-sublocale
lattice, meets equal to zero admit countable reduction. This is the
Lindelöf property of the dual frame. Take a sequence $c_i\in I$
of witnesses, padding with zero if needed, and put

$$
 d_i=b\wedge c_i\wedge\left(\bigvee_{j<i}c_j\right)^c.
$$

These belong to $I$ and are disjoint. If $Y$ misses all of them,
induction shows $Y\wedge b$ misses every $c_i$, hence is zero. This
proves (1) for $d_i,b$. Closure under partition sums forces $b\in I$.

The exact general hypotheses for this argument are now visible.
For a coframe with a complemented meet basis and countable reduction
of meets equal to zero, the trace formula works iff every partition
sum satisfies (1). This last property is called `PartitionSound` in
Lean. It is necessary because every $I_Y$ must be closed under the
prescribed sums. Countable hit tests are a sufficient condition.
These properties belong to the region lattice, so one countably
based presentation suffices regardless of the current observations.
A [countable crowded space](CROWDED_COUNTEREXAMPLE.md) shows that
regularity and a faithful finite law together do not suffice. The
[discrete test](DISCRETE_TEST.md) describes what changes when one
also knows the probabilities of complemented regions.

## Maps

A Boolean homomorphism on the complemented parts of two such lattices
extends to a unique coframe map exactly when it preserves partition
sums. For each partition sum of the source it suffices to verify the
**full** supremum of the images. Indeed, for a subfamily with join $v$,
the image of $v$ separates the two sides. Intersecting this separator
with the full target supremum gives the required target subjoin.
An order isomorphism preserves the tests in both directions.

For arbitrary σ-frames the exact criterion with the ambient relations
supplied is preservation of (1) for disjoint sequences. For a Boolean
map $g$, the unique possible extension is

$$
 F(A)=\bigwedge_{c\in I_A} g(c)^c .
$$

For fixed $Y$, the family $g^{-1}I_Y$ is closed under the genuine
covers of the source. By the refinement argument it is the trace of
a region $H(Y)$. Then $Y\le F(A)$ iff $H(Y)\le A$, proving preservation
of arbitrary meets. The coframe law and $c\wedge d\in I_{A\vee B}$
for $c\in I_A,d\in I_B$ give preservation of binary joins. Bottom
and the action on complemented regions follow directly.

## Lean references

* [CountableHitTests](../LocaleLean/Integration/CountableHitTests.lean)
  gives `hitTests_regions` and `split_infinite_rows`.
* [PartitionSum](../LocaleLean/Integration/PartitionSum.lean) and
  [PartitionRecognition](../LocaleLean/Integration/PartitionRecognition.lean)
  prove the equivalence with (1). [MissingSubjoin](../LocaleLean/Integration/MissingSubjoin.lean)
  gives `sequence_missing`, `missing_of_rare` and `all_complemented_iff`.
* [PartitionRefinement](../LocaleLean/Integration/PartitionRefinement.lean)
  and [ComplementedReconstruction](../LocaleLean/Integration/ComplementedReconstruction.lean)
  give `avoidAll_refine`, `partitionSound_iff` and
  `Order.PartitionIdeal.regions`.
* [ComplementedMaps](../LocaleLean/Integration/ComplementedMaps.lean),
  [PartitionMaps](../LocaleLean/Integration/PartitionMaps.lean) and
  [PartitionImages](../LocaleLean/Integration/PartitionImages.lean)
  give `respects_iff_extends`, `partitions_iff_regions`, `complementedIso`
  and `covers_iff_lub`. See also the [probability version](MARKED_FACES.md).
