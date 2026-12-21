# Every coframe map is piecewise a locale map

Take regular σ-frames $X,Y$, and suppose $X$ is countably based with
a faithful finite law. Write $L_X=\mathcal S(X)$, $O_u$ for an open
region and $C_u$ for its closed complement. Write $X|A$ for the
quotient σ-frame of a region $A$, with quotient map $\pi_A$.

The following are equivalent for a function $F:L_Y\to L_X$.

* $F$ preserves arbitrary meets and finite joins.
* There is a countable disjoint closed partition $A_i=C_{u_i}$ of
  the domain and a σ-frame homomorphism $f_i:Y\to X|A_i$ on each
  piece such that $F$ is the pasting of their pullbacks.

The second condition asks for no agreement between different pieces.
Given a partition and maps, pasting always defines a coframe map.
Given $F$ and a partition on which it is possible, the maps are unique.
Partitions can vary. Empty pieces are allowed.

For an order isomorphism, assume also that $Y$ is countably based.
There are countable disjoint closed partitions $A_i$ in $X$, $B_i$
in $Y$, with $F(B_i)=A_i$ and logic isomorphisms
$$ f_i:Y|B_i \simeq X|A_i $$
inducing the whole action. Conversely any such paired partitions
and logic isomorphisms give an order isomorphism of region lattices.
One faithful finite law on $X$ suffices for the forward assertion.

All these results are proved in Lean. They apply to every symmetry of
either [order of null exceptions](EXACT_RECONSTRUCTION.md) of the fair
coin, because the symmetry extends uniquely to the whole region lattice.
In that example every nonempty closed piece is itself
[a measured copy of the coin](../LocaleLean/Integration/CoinRegions.lean)
after normalization.

## What counts as a partition

The condition is pairwise disjointness together with
$$ \bigwedge_i O_{u_i}=0. $$
This is equivalent to every nonzero region meeting some $A_i$.
It implies the stronger form of a join identity needed here,
$$ Z=\bigvee_i(Z\wedge A_i)\qquad\text{for every region }Z. $$
Indeed if $R$ is the right side, $Z\le R\vee O_{u_i}$ for each
$i$ by binary distributivity. Taking meets and using the coframe
law gives $Z\le R$. A join equal to $1$ alone would leave this
calculation unjustified.

Restriction to $A$ is pullback along $\pi_A$. Under the isomorphism
$L_{X|A}\simeq [0,A]$ it sends $Z$ to $Z\wedge A$. For every
partition above the resulting map
$$ L_X\longrightarrow\prod_i L_{X|A_i} $$
is an order isomorphism. Its inverse takes the join in $L_X$ of
the included components. To check the $i$th component, all other
components lie below the complement of $A_i$, so one binary
distributive step suffices. These arguments work for arbitrary
complemented pieces satisfying the same coverage condition.

Consequently $F$ is a coframe map precisely when each component is.
The component on $A$ is the pullback of a unique logic map iff
$$ \forall y\in Y\quad\exists x\in X,\qquad
         F(O_y)\wedge A=O_x\wedge A. $$
Call this relative continuity on $A$. It passes to subregions.

See [RelativeContinuity](../LocaleLean/Integration/RelativeContinuity.lean)
(`visible_iff`), [PartitionProduct](../LocaleLean/Integration/PartitionProduct.lean)
and [PiecewiseMaps](../LocaleLean/Integration/PiecewiseMaps.lean)
(`coframe_iff_piecewise`).

## Finding the pieces

1. Start with an arbitrary nonzero region $D$. Its least closed
   superset $C_w$ exists by principality of σ-ideals. Every open
   meeting $C_w$ meets $D$.
2. The closed region has a countable basis and inherits a faithful
   finite valuation. More generally this holds for any region whose
   interval has no nonzero relatively complemented part rare in
   the ambient lattice. Apply the [simultaneous continuity theorem](LOCAL_CONTINUITY.md)
   to the composite with restriction to $C_w$. One nonempty
   $O_v\wedge C_w$ is a patch of continuity. It meets $D$.
3. Clopen generation of $X$ expresses $v$ as a countable join of
   clopens. Restrict by $D$ and use the local join law for opens.
   Some clopen still meets $D$ inside $C_w$. This yields a closed
   patch of continuity meeting $D$.
4. The complements of all such closed patches therefore have meet
   zero. Lindelöfness of the σ-congruence frame, in the order dual
   to regions, supplies a countable subfamily with meet zero. This
   is the precise place where countable selection is needed for the
   cover. See Manuell, [Corollary 2.53](manuell_congruence_frames.pdf)
   and the [direct Lean proof](../LocaleLean/SigmaSublocale/Lindelof.lean).
5. For each closed patch remove the preceding finite union. Intersect
   the resulting relatively open part with disjoint clopen certificates
   for the open complement of that finite union. This gives disjoint
   closed pieces. A region missing them all must miss the first
   original patch, then the second, and so on. Thus coverage survives.

Steps 1, 2 and 4 give a countable cover by **locally closed** patches
when the domain is merely fitted, retaining the basis and law hypotheses.
The target may be arbitrarily large.

See [DetectingCovers](../LocaleLean/Integration/DetectingCovers.lean),
[PiecewiseContinuity](../LocaleLean/Integration/PiecewiseContinuity.lean)
and [ClosedPartition](../LocaleLean/Integration/ClosedPartition.lean).

## Pairing the two sides

For an isomorphism the second logic acquires a faithful finite law
by transport. Apply the construction to both directions. If $A_i$
and $B_j$ are the respective partitions, refine the first by
$A_i\wedge F(B_j)$ and the second by $B_j\wedge F^{-1}(A_i)$.
These are still closed. For example, on $A_i$ the complement of
$F(B_j)$ is relatively open, by continuity on $A_i$. The two
refinements are paired exactly and the interval isomorphisms carry
relative opens onto relative opens. They therefore come from
unique logic isomorphisms on the pieces.

For a countable partition every region valuation, even an infinite
one, adds across the pieces. In particular, for finite laws on the two
regular logics, the isomorphism preserves **every region price** iff
each $f_i$ preserves prices on relative opens for the two restricted
laws. These restrictions are unnormalized. Testing the top relative
open already tests equality of the masses of the corresponding pieces.

See [PartitionIntersections](../LocaleLean/Integration/PartitionIntersections.lean),
[MatchedPartition](../LocaleLean/Integration/MatchedPartition.lean),
[RelativeIsomorphism](../LocaleLean/Integration/RelativeIsomorphism.lean),
[PiecewiseIsomorphism](../LocaleLean/Integration/PiecewiseIsomorphism.lean)
(`piecewise_iso`) and [PiecewisePrices](../LocaleLean/Integration/PiecewisePrices.lean)
(`measured_iff`).

For the distinction between this description and a single global
logic isomorphism see the [one-sided example](REGULAR_PRESENTATIONS.md#an-invertible-action-with-only-one-direction-observable).
[Equivariance under the bilateral shift](SHIFT_RECONSTRUCTION.md)
forces global observability.
