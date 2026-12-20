# When every ordinary price misses the same distinction

There are $2^{\mathfrak c}$ pairwise nonisomorphic σ-sublocale lattices
with matching ordinary outer prices of **every complemented region under
every probability**, where $\mathfrak c=2^{\aleph_0}$. The identifications
preserve the Boolean order of the complemented regions, fair mixing,
faithfulness, which probabilities extend, and Boolean prices for all
extendible probabilities. A single additional law's Boolean zeros on
all regions suffice in these examples.

The theorem concerns unlabeled observations. Giving the original opens
would distinguish the examples. The extra price information in
[marked certainty faces](MARKED_FACES.md) also distinguishes them.

## One filter, two spaces

Let $F$ be a proper filter on a countably infinite set $D$ containing
all cofinite sets. Use the topology with opens $\varnothing$ and the
members of $F$. Let $X$ be its σ-frame of opens. There are two kinds
of σ-frame point. The old points evaluate membership at $d\in D$.
One further point $g$ accepts **every nonempty open**. Finite
intersections of nonempty opens are nonempty, so this is a point.

Write a region as $(S,b)$ where $S\subseteq D$ lists its old points
and $b$ is the truth value of containing $g$. The exact range is

$$
   b=1 \quad\text{or}\quad S^c\in F ,
$$

with coordinatewise order. Thus these are precisely the closed sets of
the following Hausdorff space. Isolate the old points and take the
neighborhoods of $g$ to be the sets containing $g$ whose old part is
in $F$. This space is the [topology on extreme laws](POINT_RECOVERY.md).
The original observable topology on $D$ has no isolated points.

Here is the key order argument. If $U$ is a nonempty open and $S\subseteq U$,
then the region lies below $O_U$. For each $d$ outside $U$, the open
$U\cup\{d\}$ differs from $U$ only on the old point $d$, so the two
open tests agree on the region. Their countable union together with
$U$ is the whole space. This makes $U$ true there. To compare two
regions one can now test the open equalities of the second on the
first. The bit $b$ deals with an equality involving an empty open.

The join of the old atoms in $S$ acquires $g$ exactly when
$S^c\notin F$. One direction follows by bounding that join by the
closed complement of an open through $g$. For the other, any equality
of opens on all of $S$ must respect nonemptiness since every nonempty
open meets $S$. One may always add $g$ by a finite join.
The order formula gives every region and proves there are no other
atoms, hence no other points.

A region is complemented exactly when both it and its set complement
satisfy the range condition. Thus its old part belongs to the Boolean
algebra

$$
  C_F=\{S\subseteq D\mid S\in F\text{ or }S^c\in F\}.
$$

For a complemented region the bit equals $[S\in F]$.
The atom $g$ is the unique uncomplemented atom. It is also the least
dense region for this presentation. **The original opens are intrinsic**
in this example. They are bottom and the complemented regions above
the unique uncomplemented atom. This identifies the given family
without asserting that every possible presentation has this form.

See [FilterOpens](../LocaleLean/Integration/FilterOpens.lean),
[FilterRegions](../LocaleLean/Integration/FilterRegions.lean) and
[FilterMarks](../LocaleLean/Integration/FilterMarks.lean), especially
`below_nonempty`, `order`, `regions`, `pointEquiv`, `intrinsic` and
`event_mark`.

## A sharp countable-selection test

The order of complemented regions has a
[partition test](COMPLEMENTED_RECONSTRUCTION.md). For a disjoint
sequence and its Boolean supremum, even requiring every subfamily to
have a Boolean supremum can leave a nonzero part of the total disjoint
from every cell. The test asks that there be no such part.

Here the test is sound iff **no** map $f:D\to\mathbb N$ sends $F$ to
a free ultrafilter. This says there is no labeling for which all fibers
have large complement and the filter decides every union of fibers.

* Such a labeling gives complemented cells missing $g$, with all
  Boolean partial sums and Boolean total one. Even their join in the
  region lattice is top, since all old points occur. The failure occurs
  on restriction to the atom $g$ itself. No cell meets it.
* Conversely a failure must occur at $g$. Each old point is complemented
  and hence cannot be missed by the cells inside their Boolean total.
  Label each such point by its unique cell. Outside that total give the
  points arbitrary labels. The total contains $g$, so its old part is
  large. Each cell misses $g$. Every choice of labels is decided by
  testing which side of the corresponding separator contains $g$.

Thus the [discrete marked test](DISCRETE_TEST.md) can succeed where
this unmarked test fails. All nonempty regions carry point laws, so
the marked test succeeds for **every** filter here.
See [FilterPartitions](../LocaleLean/Integration/FilterPartitions.lean),
`sound_iff`, and [UltrafilterLogic](../LocaleLean/Integration/UltrafilterLogic.lean),
`gap_test`.

## What the prices record

The band algebra is the powerset of $D\sqcup\{g\}$. A probability is
described by its masses $w_d$ and $w_g$ on these points, summing to one.
For $A=(S,b)$ the prices are

$$
\begin{aligned}
  \beta(A)&=\sum_{d\in S} w_d+b w_g,\\
  \mu^*(A)&=\sum_{d\in S}w_d+[A\ne 0]w_g.
\end{aligned}
$$

Indeed the ordinary price of any region for any finite law on a
σ-frame is the Boolean price of its fitted hull, the meet of its open
supersets. Here that hull keeps $S$ and adds $g$ to every nonempty
region. Co-singletons exclude each old point outside $S$.

Faithfulness means $w_d>0$ for every old point. A probability extends
to regions iff $w_g=0$. The only nonempty rare region is $g$. A faithful
law exists, so [countable selection](COUNTABLE_EXTENSION.md) forces
every extension to agree with the Boolean price and rules out a charge
on $g$. In particular the ordinary zeros of the law concentrated at $g$
are trivial. Its Boolean zeros are exactly the small sets $S^c\in F$
with $b=0$. Their order alone reconstructs the whole lattice by the
[one-point formula](ONE_POINT_RECONSTRUCTION.md), including $g$ and
the distinguished observable family.

The formal prices in [FilterPrices](../LocaleLean/Integration/FilterPrices.lean)
are written as evaluations of events. The sums above use countable
additivity on the countable point set.

## Free ultrafilters

For a free ultrafilter on $\mathbb N$, $C_F$ is the **entire** powerset.
The Boolean operation on old parts has forgotten how each complemented
region decides $g$. The ordinary price on nonempty complemented regions
always includes $w_g$, independently of that decision. Matching the
old labels and $g$ therefore preserves all the data listed at the start.
For a faithful law the ordinary zero order is a singleton, or a two-element
chain if the law extends.

An isomorphism of the full region orders must fix the distinguished
atom and permute the old ones. By the formula for the observable opens,
this permutation must carry one filter to the other. Conversely such a
permutation transports the region description. There are
$2^{\mathfrak c}$ free ultrafilters and at most $\mathfrak c$
permutations. This gives $2^{\mathfrak c}$ different isomorphism types.

The cardinal argument uses Mathlib's ultrafilter cardinality theorem.
[UltrafilterTypes](../LocaleLean/Integration/UltrafilterTypes.lean)
proves `isomorphic_iff`, [UltrafilterData](../LocaleLean/Integration/UltrafilterData.lean)
constructs the matched data, and
[UltrafilterDiversity](../LocaleLean/Integration/UltrafilterDiversity.lean)
proves `diversity`. For the different obstruction in a regular fitted
presentation see [the crowded example](CROWDED_COUNTEREXAMPLE.md).
