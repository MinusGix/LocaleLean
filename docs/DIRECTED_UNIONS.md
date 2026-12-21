# Regions and prices on countably directed unions

Suppose a σ-frame $Y$ is the union of embedded σ-frames $X_i$ indexed
by a preorder in which every countable family has an upper bound.
Write $e_i:X_i\to Y$ and $f_{ij}:X_i\to X_j$ for the embeddings, with
$e_j f_{ij}=e_i$. The maps $f_{ij}$ are given for $i\le j$.
No basis or finiteness hypothesis is imposed here.

Write $L_i=\mathcal S(X_i)$ and $L=\mathcal S(Y)$. For a homomorphism
$f$ on opens write $f^*$ for the induced pullback of regions and $f_!$
for the left adjoint. In the source of $f$, $f_!A$ identifies exactly
the pairs that become equal after applying $f$ and restricting to $A$.
In particular $f_!A\le D\iff A\le f^*D$. Injectivity of $f$ gives
no general cancellation law on regions.

## An inverse limit and an eventual comparison

There is an order isomorphism
$$
 L\ \simeq\ \{(B_i)\in\prod_i L_i:\ f_{ij!}B_j=B_i\quad(i\le j)\},
 \qquad A\longmapsto(e_{i!}A)_i.
$$
The inverse takes $(B_i)$ to $\bigwedge_i e_i^*B_i$.

To prove this, identify a pair of opens if it is represented by a
pair identified in some stage. For any family satisfying
$B_j\le f_{ij}^* B_i$, those identifications persist. Transitivity,
compatibility with finite meets, and compatibility with countable
joins are checked by taking a common upper stage for the witnesses.
This gives a σ-congruence. For a coherent family, restriction to
each stage gives exactly the prescribed congruence, since passing to
a later stage also reflects the equations. Equality of all restrictions
determines a congruence, as any two opens occur together.

For $A\in L_i$ we also have
$$
 e_{j!}e_i^*A=\bigwedge_{k\ge i,j} f_{jk!}f_{ik}^*A.
$$
Indeed generate the global congruence from $A$ by using its pullbacks
on stages above $i$ and the trivial equivalence elsewhere. The same
persistence argument says every equation in it holds at a stage.
Testing equations from $j$ gives the formula.

If $B\in L_j$ is Lindelöf in the dual frame, the result sharpens to
$$
 e_i^*A\le e_j^*B\quad\Longleftrightarrow\quad
 \exists k\ge i,j,\ f_{ik}^*A\le f_{jk}^*B.
$$
The direct images in the meet decrease at refinements. Dual
Lindelöfness reduces the required inequality to countably many of
them. Take a common upper bound and use adjunction. In particular
this applies to every $G_\delta$ region $B$, including bottom.
For an arbitrary region on the left, eventual emptiness follows
from global emptiness. A common refinement handles countably many
such claims at once.

## Gluing prices

Suppose $\nu_i$ are σ-valuations on $X_i$ satisfying
$\nu_j f_{ij}=\nu_i$. There is a unique σ-valuation $\nu$ with
$\nu e_i=\nu_i$. Every countable list of opens lies in a common
stage, so the valuation axioms pass to the union.

Both of these price formulas are **attained minima**.
$$
 \nu^*(A)=\min_i\nu_i^*(e_{i!}A),\qquad
 \nu^*(e_i^*D)=\min_{j\ge i}\nu_j^*(f_{ij}^*D).
$$
Here $A\in L$, $D\in L_i$ are arbitrary. Neither formula assumes
fittedness. For the first, every open upper bound of a stage image
gives an open upper bound of $A$ at the same price. Conversely choose
a sequence of open bounds approaching the infimum upstairs. One
stage contains them all. For the second, a global open upper bound
of $e_i^*D$ comes from some stage. Use eventual comparison with that
open to get a bound at a common refinement. Take another common
refinement for a countable sequence approaching the infimum. These
arguments also hold for infinite values. In each formula the prices
decrease with refinement, so equality persists.

For exact null exceptions write $Q_i=\{A\in L_i:\nu_i^*(A)=0,\
A\text{ is }G_\delta\}$. Pullbacks preserve $G_\delta$ presentations and
cannot increase outer prices. Every global $G_\delta$ is a pullback,
since the defining opens fit in one stage. If its price is zero, the
second minimum formula ensures that at some refinement the representing
stage region already has price zero. Thus **global exact exceptions
are the direct limit of the $Q_i$** with eventual comparison.
For fitted $Y$ the
[filter completion](EXACT_RECONSTRUCTION.md) gives all null pieces.

This last argument does not require that every global null region
be a pullback. To see the danger of assuming this for arbitrary
regions, consider an uncountable discrete set $S$ and the σ-frame
of its countable and cocountable subsets. It is the union of the
σ-frames allowing arbitrary distinctions on a countable $D\subset S$
and none outside. The join of point regions for a subset with both
it and its complement uncountable has that subset as its trace on
ordinary points. Indeed every omitted point can be excluded by an
open containing the chosen points. A stage pullback has constant
membership on $S\setminus D$, since the corresponding points have
identical restrictions. This last example is a paper observation.

## Lean proofs

* [DirectedUnion](../LocaleLean/Integration/DirectedUnion.lean) gives
  the σ-frame colimit and common-stage lemmas.
  [UnionValuations](../LocaleLean/Integration/UnionValuations.lean)
  gives `valuation`, `price_min` and `prices`.
* [UnionCongruence](../LocaleLean/Integration/UnionCongruence.lean)
  and [UnionRegions](../LocaleLean/Integration/UnionRegions.lean)
  give `regions` and `regions_symm`.
  [StageImage](../LocaleLean/Integration/StageImage.lean)
  and [LaterComparison](../LocaleLean/Integration/LaterComparison.lean)
  prove `direct_pull` and `later_le`.
* [UnionPullbackPrices](../LocaleLean/Integration/UnionPullbackPrices.lean)
  and [UnionExact](../LocaleLean/Integration/UnionExact.lean) prove
  `pull_price_min`, `exact_onto` and `exact_le_iff`.
  [RefinementCollapse](../LocaleLean/Integration/RefinementCollapse.lean)
  proves `eventually_bot_family`.
* [StageOrders](../LocaleLean/Integration/StageOrders.lean),
  [ExceptionLimit](../LocaleLean/Integration/ExceptionLimit.lean)
  and [SectionComparison](../LocaleLean/Integration/SectionComparison.lean)
  package the limit orders using only comparisons and transitions.
  See [the coin-copy application](COIN_COPIES.md).

For the [construction of the union](DIAGRAM_RECOGNITION.md#gluing-logics)
from arbitrary countably directed diagrams of σ-frame embeddings see
[DiagramUnion](../LocaleLean/Integration/DiagramUnion.lean).
