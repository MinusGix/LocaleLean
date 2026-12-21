# Identical probabilities on complemented regions, different lattices

Take the discrete natural numbers and a particular countable
Hausdorff space without isolated points. Both have bases of clopen
sets. Their σ-frames of opens are regular, fitted and admit faithful
probability laws. There is a matching of their probabilities and of
their complemented regions with the following properties.

* The probabilities correspond by a midpoint bijection. Faithful
  laws correspond to faithful laws.
* Both orders of complemented regions are $\mathcal P(\mathbb N)$.
  The matching is a Boolean isomorphism. **Every probability of
  every complemented region agrees** under the matching, using
  ordinary outer prices.
* The two directions on probabilities pass all three [marked face
  tests](MARKED_FACES.md#the-map-theorem). In both systems every
  probability band is marked.

Yet the lattices of all regions are **nonisomorphic**. On the
discrete space every region is complemented. On the crowded space,
the least dense sublocale $D$ is nonempty, uncomplemented and null
for every finite law. All [overlaps of complementary band
supports](BOUNDARY_RECONSTRUCTION.md) are empty. The map of laws
from the crowded to the discrete system has no coframe lift.

This gives two failures without a countable basis. Even very rich
numerical data on complemented regions can miss part of the lattice,
and support overlaps can miss nonempty null regions.

## The region calculation

For a space $T$ let $p_x$ denote the atom of $\mathcal S(\mathcal O(T))$
given by the kernel of evaluation at $x$. The join of all $p_x$ is
top because opens are actual sets of points. For each region $A$
write $|A|=\{x:p_x\le A\}$. Every complemented region $c$ is the
join of the $p_x$ it contains. Indeed a complemented element in a
coframe distributes over arbitrary joins. Thus $c\mapsto |c|$
reflects order. Every locally closed set occurs, by intersection
of an open and a closed region.

In a $T_1$ space each $p_x$ is the closed complement of the open
region of $T\setminus\{x\}$. Thus joining any subset of points has
exactly that footprint. Double co-Heyting negation of $A$ is the
join of the $p_x$ it contains, and the order of regular regions is
$\mathcal P(T)$.

On a **countable Hausdorff** space every finite law has a
cocontinuous extension. Here is a proof that does not use regularity
or a countable basis.

1. The intersection in region order of all open neighbourhoods of
   $x$ is $p_x$. Cover the complement of $x$ by countably many
   opens, each disjoint from some neighbourhood of $x$. Intersection
   with an arbitrary region distributes over a countable join of
   open regions.
2. Consequently the Boolean price of $p_x$ equals its ordinary
   outer price by continuity on filtered meets. A finite law with
   zero price at every point is zero by countable subadditivity of
   ordinary outer price.
3. A law carried by a rare region has zero price at every point,
   since the point atoms are complemented. Therefore every finite
   law gives Boolean price zero to every rare region. Apply the
   [extension criterion](COUNTABLE_EXTENSION.md).

A positive geometric mixture of a list of all the point laws is
faithful on a nonempty countable space. Thus the [band
representation](BAND_REPRESENTATION.md) identifies the probability
bands with $\mathcal P(T)$ and $b(A)$ with $|A|$. When every subset
of $T$ is locally closed, every band is marked. The band isomorphism
then supplies the asserted matching of laws and prices.

On the discrete natural numbers the σ-ideals are principal and the
base is Boolean, so every region is closed. On the crowded space
every co-singleton is a dense open. Their open regions all contain
$D$, which therefore contains no $p_x$. The region $D$ is nonzero,
so it cannot be complemented. It is precisely the kind of obstruction
detected by [the discrete test](DISCRETE_TEST.md). The singletons
have every partial sum in the complemented order and their join is
top even in the full lattice. Yet they all miss $D$. A coframe lift
of the indicated map of laws would make the complements of these
singletons have zero meet, which is impossible.

## Constructing the space

A space in which every dense set is open is called *submaximal*.
In such a space every $S$ is locally closed, since
$S\cup\operatorname{int}(S^c)$ is dense. The construction below
gives a countable crowded submaximal Hausdorff space with a clopen
basis, using choice. The clopen basis ensures the regularity
conclusion, while countability makes every open a countable join
of clopens. There is no assumption on the size or cofinality of
the continuum $\mathfrak c$.

Index a family of sets $A_i\subseteq\mathbb N$ by
$i\in\mathcal P(\mathbb N)$. Keep every finite pattern of memberships
and nonmemberships infinite. Call the realization of such a pattern
a cell. For a starting family use the countable set of rows
$(d,F,k)$, where $d\subseteq\mathbb N$ is finite,
$F\subseteq\mathcal P(d)$, and $k\in\mathbb N$. The row belongs to
$A_i$ iff $i\cap d\in F$. For any finite list of distinct indices
choose $d$ separating them, choose the prescribed $F$, and vary $k$.

Process the subsets $S$ of the rows in a well order of initial
ordinal $\mathfrak c$. At each step fix at most countably many
coordinates permanently.

* If a cell meets $S$ only finitely often, freeze its coordinates.
* Otherwise take fresh distinct coordinates $i_n$, one for each
  $n\in\mathbb N$. Replace their sets by
  $(A_{i_n}\cup\{n\})\cap S$ and freeze these coordinates.
  Their union is $S$. Every finite pattern still occurs infinitely
  often. In its old cell intersect with $S$ and discard the finitely
  many exceptional $n$ appearing in the pattern.

Before any proper stage fewer than $\mathfrak c$ coordinates are
fixed, by multiplication of infinite cardinals. At limits each
finite pattern agrees with some earlier stage. The Lean proof uses
Zorn's lemma on partial histories with an initial segment of tasks
already decided.

Give the rows the topology with cells as clopen basis. Each cell
is infinite. Every set meeting each cell infinitely is open. In
particular cofinite sets are open, so the clopen basis separates
points and gives Hausdorffness. Every dense set meets each cell
infinitely, since a finite intersection could be deleted. This
gives the required space.

## Lean references

* [SpatialRegions](../LocaleLean/Integration/SpatialRegions.lean),
  [CountableHausdorff](../LocaleLean/Integration/CountableHausdorff.lean)
  and [SpatialBands](../LocaleLean/Integration/SpatialBands.lean)
  give `pointsIso`, `universal`, `regularSets`, `bands_region` and
  `unsound`.
* [CrowdedBits](../LocaleLean/Integration/CrowdedBits.lean),
  [CrowdedChoices](../LocaleLean/Integration/CrowdedChoices.lean),
  [CrowdedRecursion](../LocaleLean/Integration/CrowdedRecursion.lean)
  and [SubmaximalSpace](../LocaleLean/Integration/SubmaximalSpace.lean)
  give `CrowdedBits.space`. [CrowdedTopology](../LocaleLean/Integration/CrowdedTopology.lean)
  gives a shorter variant without the clopen basis conclusion.
* [CrowdedLogic](../LocaleLean/Integration/CrowdedLogic.lean)
  gives `exists_example`, `outer_zero` and `boundary_empty`.
  [FullMarks](../LocaleLean/Integration/FullMarks.lean) and
  [MarkCounterexample](../LocaleLean/Integration/MarkCounterexample.lean)
  give `ProbabilityLaw.SameData` and `CrowdedLogic.failure`.
