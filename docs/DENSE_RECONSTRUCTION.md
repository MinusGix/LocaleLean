# Recovering the whole locale of regions from dense exceptions

Let $D$ be the smallest dense sublocale of the random fair-coin locale.
Write $P_d$ for the dense null pieces and $Q_d$ for those dense null
pieces that are countable meets of open sublocales. Density here means
containing $D$. **Either order determines the pair $(L,D)$**, where
$L$ is the entire sublocale lattice.

The order $Q_d$ has no least element. In particular the input need not
contain $D$, or even a single subpiece of $D$. The result reconstructs
the region lattice with a distinguished region. Recovering the
observable opens requires additional information.

## The three operations

| Start with | Apply | Result |
|---|---|---|
| $Q_d$ | Nonempty upper sets closed under countable nonempty meets, ordered by reverse inclusion | $P_d$ |
| $P_d$ | Lower sets closed under all joins bounded in $P_d$, including the empty join | $M=[D,\top]$ |
| $M$ | Partition ideals of its complemented order, ordered by reverse inclusion | $L$ |

The first step uses upper envelopes by exact nulls. Every such envelope
of a dense piece is dense. The second step is the interval form of
[reconstruction by nulls](RELATIVE_NULLS.md). The first two steps
are canonical trace maps. They preserve the locations of the given
pieces in the interval.

In step 3 take the order of elements of $M$ that have a complement.
Retain lower sets containing bottom and closed under the following
sums. A disjoint sequence has an admissible sum if its supremum and
every subfamily supremum exist **in that order**. These are the
[partition ideals](COMPLEMENTED_RECONSTRUCTION.md). There is no
choice of an observable logic in this step.

For an ideal $I$ in step 3 take
$$
   E(I)=\bigwedge\{z\in M:\exists c\in I,\quad
               z\wedge c=0_M,\ z\vee c=1_M\}.
$$
Under the reconstruction, $E$ is precisely $A\mapsto A\vee D$.
The **greatest** reconstructed element sent to $0_M$ is $D$.
Each input element of $M$ is the greatest member of its own fibre.
Thus its position in the final lattice is recovered too.

See [DenseReconstruction](../LocaleLean/Integration/DenseReconstruction.lean)
(`fromDenseNull`, `fromDenseExact` and their `_mark` theorems),
[PartitionCompletion](../LocaleLean/Integration/PartitionCompletion.lean)
and [RecoverBeforeQuotient](../LocaleLean/Integration/RecoverBeforeQuotient.lean).

## The obstruction that makes step 3 necessary

The nonempty $D$ contains no nonempty $G_\delta$. Hence it is absent
from $Q_d$. Its null $G_\delta$ supersets meet to $D$, so there can be
no least one. The least element of $P_d$ fails the countable meet
witness property possessed by the bottom of every null order.
Similarly the least element of $M$ fails this property for region
lattices. Consequently

* $P_d$ is not isomorphic to the entire null order of any σ-valuation
  on any σ-frame.
* $M$ is not isomorphic to the region lattice of any σ-frame.

These are `denseExact_no_least`, `dense_not_null_order` and
`dense_not_regions`. See [interval realization](INTERVALS.md)
and [the original example inside $D$](EXACT_EXCEPTIONS.md).

## The quotient criterion

For a coframe let $\neg x=\top\setminus x$ be its co-Heyting
supplement, the least $y$ with $x\vee y=\top$. Call
$x=\neg\neg x$ regular. The boundary in the following argument is
$$
                       B(x)=\neg x\wedge\neg\neg x.
$$
On coins these are exactly [the overlaps](BOUNDARY_RECONSTRUCTION.md)
of the carriers of complementary events.

Suppose $F:L\to M$ is a surjection preserving arbitrary meets, binary
joins and bottom. The receiving complete lattice inherits coframe
distributivity. Assume $F$ reflects top. Then

1. $F$ reflects order on complemented elements, by comparing with a
   complement on the other side of the join.
2. $F(\neg x)=\neg F(x)$. Indeed, every candidate supplement
   downstairs lifts, and top is reflected.
3. The induced embedding on complemented elements is onto iff
   $F(B(x))=0$ implies $B(x)=0$ for every $x$.

For sufficiency in 3 lift a complemented element to $x$. The images
of $\neg x$ and $\neg\neg x$ are the complement and the element
itself. Their intersection vanishes downstairs, hence upstairs.
For necessity, if their images are complementary, lift that pair to
complemented $c,c'$ upstairs. Reflection of top forces
$\neg x\le c$ and $\neg\neg x\le c'$ in the corresponding order.

The hypotheses on $L$ for partition reconstruction are separation
by complemented supersets, countable reduction of meets equal to
bottom and validity of the partition covers. All hold on the
sublocale lattice of any countably based σ-frame. The isomorphism
on complemented elements now gives step 3, with $A$ represented by
the images of all complemented regions disjoint from $A$.
Preservation of arbitrary meets yields $E=F$.

For $F(A)=A\vee T$, reflection of top is exactly rarity of $T$.
Condition 3 says that $T$ contains no nonempty whole boundary.
Both conditions are hereditary in $T$.

See [ComplementLifting](../LocaleLean/Integration/ComplementLifting.lean)
(`clopens_iff`) and [RecoverUpper](../LocaleLean/Integration/RecoverUpper.lean)
(`recoverUpper`, `evaluate_upper` and `recover_mark`).

## A stronger separation theorem

Assume a countable basis, generation of opens by clopens, absence of
atoms in the region lattice and a faithful finite law. Let $K$ be a
region such that every cover by arbitrary regions admits a countable
subcover. **No nonempty countable meet of regular regions lies below
$K$.** In particular $K$ contains no nonempty whole boundary. Each
$K$ is null, and $D$ is such a $K$.

Here is the proof of the stronger statement. Write $D_u$ for the
smallest dense part of the closed complement of $u$. A basic formula is
$$
  D_u\le R\quad\Longleftrightarrow\quad
  \forall x,\quad R\wedge O_x\le O_u\ \Longrightarrow\ x\le u .
$$
If $\bigwedge_i R_i$ is nonempty, it contains some $D_u\ne0$ by
clear generation. Write $K=\bigvee_i D_{u_i}$, possible by countable
selection. Construct a proper open $v\ge u$ with $K\le O_v$ and
$D_v\le R_i$ for every $i$. This contradicts
$\bigwedge_i R_i\le K$, since $D_v$ is nonempty and disjoint from $O_v$.

Start with the removed open $s=u$. Enumerate pairs of an index $i$
and a basic open $x$. Each stage adds an arbitrarily cheap clopen to
$s$, meeting $x$ outside $u_i$ whenever $x\nleq u_i$. Such clopens
exist by the small clopen cover theorem. In the limit these positive
tests say exactly $D_{u_i}\le O_v$.

To maintain the other requirements, whenever $R_i\wedge O_x\nleq O_s$
protect the strict inequality
$$
            \mu(s)<\mu^*(O_s\vee(R_i\wedge O_x)).
$$
Equality would make the excess outside $O_s$ rare. Every complemented
part of $R_i$, cut by $O_x$ and the complement of $O_s$, would have to
vanish. Regularity says $R_i$ is generated by its complemented parts.
Cutting by a complemented region preserves arbitrary joins. This gives
the contradiction $R_i\wedge O_x\le O_s$.

Maintain a decreasing real upper bound on the cost of removal.
Choose the next bound strictly between the current cost and both the
old bound and any protected right hand side. Make the new hit cheap
enough to stay below it. Continuity on increasing sequences bounds
the final cost by each new bound. Thus $v$ is proper. If
$R_i\wedge O_x\le O_v$, this had to hold already with the then-current
$s$. But $s$ is $u$ enlarged by one clopen, so $D_s\le R_i$ follows
from $D_u\le R_i$ by testing on the complementary clopen. Hence
$x\le s\le v$. The basis and the displayed formula yield $D_v\le R_i$.

The formal lemmas are `gap` and `small_hit` in
[RegularAvoidance](../LocaleLean/Integration/RegularAvoidance.lean),
`preserve`, `survivor` and `disjoint_classes` in
[RegularSurvivor](../LocaleLean/Integration/RegularSurvivor.lean).
[NullSupersets](../LocaleLean/Integration/NullSupersets.lean)
gives the reconstruction for **every $T\le K$**, using just the null
supersets of $T$ or just its exact null supersets.

## Exact exceptions contain whole boundaries

There is a converse obstruction. Under the quotient criterion, if the
bottom of $M$ also has countable meet witnesses then $F$ is injective.
Indeed the inverse on complemented elements respects formal partitions.
Their validity in $L$ gives a coframe map back to $L$, inverse on all
elements by complemented separation.

Now take a rare $G_\delta$ region $A$ on a countably based fitted
logic. Its upper interval has a σ-frame presentation and therefore
passes the bottom test. If $A$ contains no nonempty boundary, the
projection is injective, so $A=0$. Apply the same argument to cuts of
$A$ by complemented elements. These cuts are still rare $G_\delta$
regions, so complemented separation gives
$$
                         A=\bigvee_{B(x)\le A}B(x).
$$
On the coin, even though every exact exception is generated by whole
event boundaries, no countable family of such boundaries can cover
a nonempty exact exception. Each boundary contains no nonempty exact
subpart and this property is [closed under countable joins](NO_EXACT_PARTS.md).

These results are `injective_of_small` in
[LiftFromQuotient](../LocaleLean/Integration/LiftFromQuotient.lean)
and `exact_boundaries`, `exact_decomposition`, `exact_not_countable` in
[WholeBoundaries](../LocaleLean/Integration/WholeBoundaries.lean).

## What the symmetries tell us

The isomorphisms of exact null supersets, null supersets, upper
intervals and marked ambient lattices are in canonical bijection, for
the regions $T\le K$ above. Lift an interval isomorphism on complemented
elements, use partition reconstruction, then use generation by
complemented constraints for uniqueness. In particular both dense
orders have symmetry group exactly the stabilizer of $D$ in
$\operatorname{Aut}(L)$.

This still permits the following freedom. For each subset of the bit
indices, toggle those bits on an invariant nonempty closed part with
empty interior and act identically on its open complement. The latter
contains $D$. The result preserves every price and fixes **every**
region below $D$ individually. Exactly the toggled bit observations
leave the open family. To distinguish the actual family, one option
is the [marking of Boolean pieces](BOOLEAN_RECONSTRUCTION.md).

See [UpperIsomorphisms](../LocaleLean/Integration/UpperIsomorphisms.lean),
[AboveSymmetries](../LocaleLean/Integration/AboveSymmetries.lean)
and [DenseSymmetries](../LocaleLean/Integration/DenseSymmetries.lean)
(`denseExactEquiv` and `switchExactDense_moved`).
