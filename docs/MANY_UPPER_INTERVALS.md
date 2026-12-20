# The number of orders of null supersets

Fix **any nonzero whole boundary** $B=R\wedge\neg R$ of a regular
event $R$ in the random coin. Let $\mathfrak c$ be the continuum.
There are $2^{\mathfrak c}$ nonzero $T\le B$ whose following orders,
taken separately, are pairwise nonisomorphic.

| Input | Order |
| --- | --- |
| Complemented decisions | $C([T,1])$ |
| All supersets | $[T,1]$ |
| Null supersets | $P(T)$ |
| Exact null supersets | $Q(T)$ |
| Exterior decisions | $\{a\in C(L):a\wedge T=0\}$ |

All these $T$ are null and contain no nonzero exact part. None
of the upper intervals has a presentation based at a member of
$N_2$, the class avoiding whole boundaries. None has a
[maximal marking](MARKING_ORDER.md). The count is the largest
possible since the [entire null order](CLASSICAL_NULLS.md) has
size $2^{\mathfrak c}$.

## Recording subsets of the reals

The [branching lemma](RARE_BRANCHING.md) applies to $B$. Obtain
continuum many complemented cuts $a_i$ with the $B\wedge a_i$
nonzero and pairwise disjoint. Each is itself a whole boundary
$B_i$ of $R_i=R\wedge a_i$. For an arbitrary set of indices $S$
put $W_S=\bigvee_{i\in S}B_i$. Then

$$
            B_i\le W_S\quad\Longleftrightarrow\quad i\in S .
$$

For $i\notin S$ all the joined terms lie under $a_i^c$. Thus
$W_S\le B$ and the pattern of contained boundaries records $S$.
There is no appeal to arbitrary distributivity of intersection.

## Forgetting the marked copy

Merely producing different patterns would distinguish labelled
presentations. The problem is to bound how many can have the same
**unlabelled** Boolean order. Fix a target $M=[T,1]$. For a possible
source $[A,1]$ with $A$ rare, let $q$ denote its projection.
For each regular $U$ there is a detection formula

$$
 U\wedge\neg U\le A
 \quad\Longleftrightarrow\quad
 \exists c\in C([A,1]),\
       \forall a\in C(L),\quad q(a)\le c\ \iff\ a\le U .
$$

In the forward direction take $q(U)$. Since the projection reflects
top it reflects comparisons with a complemented left side.
Conversely every decision lifts to a regular $V$ with
$V\wedge\neg V\le A$, by taking the double supplement of a lift.
Regular regions are determined by the complemented elements below
them, so $V=U$.

An isomorphism $C([A,1])\simeq C(M)$ transports the test. Its
composite with $q$ on complemented elements preserves partition
sums and therefore extends to a coframe map $L\to M$. This step
requires no claim that the Boolean isomorphism extends to an
isomorphism of intervals. The map records the entire pattern by
the detection formula. There are at most $\mathfrak c$ such maps.

* A coframe map out of $L$ is determined by its values on a
  countable basis of complemented observable regions.
* Each such value has a real code. It lifts to a regular region.
  The complemented countable chain condition expresses that region
  as a countable join of complemented regions, each with a real
  code by fittedness and the countable basis.

Each Boolean isomorphism class therefore accounts for at most
$\mathfrak c$ subsets $S$. Cardinal multiplication for infinite
cardinals gives $2^{\mathfrak c}$ classes, even discarding the class
of the empty base. No continuum hypothesis enters. Choose one
representative of each remaining class.

## From decisions to the other orders

An upper isomorphism would restrict to a Boolean isomorphism.
Isomorphisms of $P(T)$ and $Q(T)$ would give upper isomorphisms by
[relative reconstruction](RELATIVE_NULLS.md). An exterior isomorphism
would do so by [small cut reconstruction](LOCAL_CUTS.md), since
all the bases lie inside a boundary. Finally an $N_2$ presentation
would give the discarded Boolean type by
[recognition of full markings](UPPER_MARKINGS.md).

There is a sharp distinction here from a single
[pair of boundary twins](BOUNDARY_TWINS.md). Twins have isomorphic
upper and lower orders simultaneously but incompatible ambient
decisions. The family here is distinguished even after the ambient
decisions have been forgotten.

## Lean sources

[BoundaryFamily](../LocaleLean/Integration/BoundaryFamily.lean)
constructs the pieces.
[DecisionBoundary](../LocaleLean/Integration/DecisionBoundary.lean)
and [DecisionTrace](../LocaleLean/Integration/DecisionTrace.lean)
prove and transport the test.
[CoframeCodes](../LocaleLean/Integration/CoframeCodes.lean) and
[BoundarySpectra](../LocaleLean/Integration/BoundarySpectra.lean)
give the bound. [ManyQuotientClasses](../LocaleLean/Integration/ManyQuotientClasses.lean)
and [ManyDecisionOrders](../LocaleLean/Integration/ManyDecisionOrders.lean)
choose the distinct types. See `examples` and `exists_examples` in
[ManyUpperIntervals](../LocaleLean/Integration/ManyUpperIntervals.lean)
and `examples_no_maximal` in
[MaximalMarkings](../LocaleLean/Integration/MaximalMarkings.lean).
