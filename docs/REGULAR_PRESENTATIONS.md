# How many regular observable logics?

Let $X$ denote the random fair-coin logic and $L=S(X)$. Put
$\mathfrak c=2^{\aleph_0}$. Keep the **whole** order of $L$ together
with the fair price of **every** region.

* With a countable basis, all regular presentations are abstractly
  isomorphic as measured logics. This is the
  [regular classification](COIN_LOGIC.md).
* Without it, there are $2^{\mathfrak c}$ **pairwise nonisomorphic**
  regular logics with precisely these data. Each can be presented
  by a proper subfamily of the actual coin opens. Each carries a
  faithful probability and has the original null order.
* Already in the countably based case a symmetry preserving all
  prices can take the open family **strictly into itself**. Thus
  preserving opens in one direction does not suffice to recover a
  logic isomorphism.

Both bounds are proved in Lean. For the upper bound see
[QuestionCount](../LocaleLean/Integration/QuestionCount.lean)
(`complemented_codes` and `family_count`). Every possible open is
complemented, hence a $G_\delta$ for the original fitted logic.
There are at most $\mathfrak c$ such regions by countable coding, so
at most $2^{\mathfrak c}$ families. Their induced orders determine
their abstract σ-frames.

## A filter determines how the rows approach a limit

Take one copy of $X$ at the limit and a row of copies indexed by
$n\in\mathbb N$. Write $x$ for the limit coordinate and $r_n$ for
the other opens. For a filter $F$ on $\mathbb N$, admit $(x,r)$
precisely when the opens

$$
 c\le x,\qquad \{n:c\le r_n\}\in F
$$

cover $x$ locally. The formal condition is that, for all $t,b$, if
$c\wedge t\le b$ for every such $c$, then $x\wedge t\le b$.
This avoids assuming arbitrary joins in the definition. The allowed
pairs form a sub-σ-frame $X_F$ of the product. It contains every
$(0,r)$ and $(x,1)$, so the [two-layer decomposition](LAYERS.md)
identifies its region lattice with

$$S(X)\times S(X^{\mathbb N}),$$

independently of $F$. A pair that is open goes to its two open
coordinates in this product. We use the probability

$$\mu_F(x,r)=\tfrac12\mu(x)+\tfrac12\sum_{n\ge0}2^{-n-1}\mu(r_n).$$

It is faithful because every weight is positive. The diagonal map
from the coin logic rules out atoms of $S(X_F)$.

### Two exact equivalences

1. **Regular iff fitted iff $F$ contains every cofinite set.** If
   cofinite sets belong to $F$, a test confined to a single row and
   clopen there remains clopen. For $S\in F$, the full limit together
   with the full rows in $S$ is clopen as well. Intersect the latter
   with diagonal clopens. These tests separate failed comparisons
   and give clopen generation by faithful countable selection.
   Conversely, if some row index belongs to every member of $F$,
   the limit open is always below the open at that row. The entire
   limit region and that row are disjoint, but all opens containing
   the limit contain the row. This contradicts fittedness.
2. **Countably based iff $F$ is countably generated.** A filter basis
   and a basis of $X$ give a basis by single rows and tails. Conversely
   record the support $\{n:r_n\ne0\}$ of each basis member seeing the
   limit. Such a support belongs to $F$. Testing a full limit with
   exactly the rows $S\in F$ forces one of those supports inside $S$.

Lean uses reverse inclusion for filters, so the first condition is
written `F ≤ cofinite`. The improper filter $\bot$ contains every set
and gives the separated product. It is countably generated.

See [LimitOpens](../LocaleLean/SigmaSublocale/LimitOpens.lean),
[LimitBasis](../LocaleLean/SigmaSublocale/LimitBasis.lean),
[LimitRegions](../LocaleLean/SigmaSublocale/LimitRegions.lean),
[CoinRows](../LocaleLean/Integration/CoinRows.lean) and
[LimitLaw](../LocaleLean/Integration/LimitLaw.lean).

## A fixed measured lattice for all these filters

Choose **one** measured logic isomorphism from the separated product
to the coin logic by regular classification. Use the product of
region lattices to transport every presentation to $L$ through this
same isomorphism. For cofinite-containing filters the two fitted
outer prices agree everywhere, since they agree on the opens of
$X_F$ and extend cocontinuously. This proves simultaneous agreement
on the entire lattice, including the null order.

Write $U_F$ for the resulting open family. The region consisting of
the limit and precisely the rows indexed by $S$ belongs to $U_F$
iff $S\in F$. Hence

$$U_F\subseteq U_G\quad\Longleftrightarrow\quad
    \text{every member of }F\text{ belongs to }G.$$

The separated family is the actual coin family. Every proper filter
therefore gives a strict subfamily. Within this construction,
$X_F\simeq X$ iff $F$ is countably generated and contains all
cofinite sets.

See [LimitCoin](../LocaleLean/Integration/LimitCoin.lean) in
`CantorSpace.LimitCoin`, in particular `measured`, `copy_iff`,
`read` and `opens_le_iff`.

## Counting abstract isomorphism types

There are $2^{\mathfrak c}$ filters on the naturals, by Mathlib's
`Cardinal.mk_filter_of_infinite`. Encode each filter $F$ by another
filter on pairs $(i,j)$, transferred to the naturals by a fixed
bijection. Require a set to contain

* all sufficiently late even places in **each** row $i$,
* all sufficiently late odd places in $F$-many rows $i$.

These filters are proper and contain every cofinite set. Odd places
recover the original filter, by testing sets with all even places.
Even places prevent a countable basis. Given purported basis sets
$B_i$, omit one even member of $B_i$ in row $i$. The resulting set
belongs to the filter and contains no $B_i$.

Finally, every isomorphism of two logics transports the corresponding
families by some symmetry of $L$. Each symmetry is coded by the images
of the countably many bit opens, each a $G_\delta$. There are at most
$\mathfrak c$ codes. Choosing one representative in each isomorphism
class therefore injects the set of codes for the filters into the
product of the set of isomorphism classes with a set of size
$\mathfrak c$. Cardinal arithmetic gives the full lower bound on
isomorphism classes. No continuum hypothesis is used.

See [RowFilters](../LocaleLean/SigmaSublocale/RowFilters.lean),
[NullMarks](../LocaleLean/Integration/NullMarks.lean)
(`symmetry_codes`) and
[LimitTypes](../LocaleLean/Integration/LimitTypes.lean)
(`distinct_regular`).

## An invertible action with only one direction observable

Take the cofinite filter itself. The measured logic isomorphism from
$X$ to $X_F$ followed on regions by the fixed presentation gives a
price-preserving automorphism $d$ of $L$ with $d[U]\subsetneq U$,
where $U$ is the original open family. Iteration in the two directions
gives a strictly nested chain indexed by the integers. In particular
there are neither minimal nor maximal members in the orbit of $U$
under price-preserving symmetries.

The resulting σ-frame endomorphism is injective, price preserving
and nonsurjective, and its action by pullback on all regions is an
order isomorphism. It is also an epimorphism. Indeed pullback is
functorial and faithful, so surjectivity on regions implies right
cancellation against maps into any σ-frame. This is an explicit
failure of reflection of isomorphisms by the region construction.

In [stream terms](STREAM_SYMMETRIES.md), there are measure-preserving
Borel $f,g$ inverse to one another modulo $\mathcal E$, both admissible,
such that $f$ is continuous on a conull $G_\delta$ and $g$ is
continuous on **no** conull $G_\delta$. Admissibility ensures that
this failure persists for every representative of that inverse action.

The single-step results are proved in
[OneSidedSymmetry](../LocaleLean/Integration/OneSidedSymmetry.lean)
(`strict_image`, `strict_pullback`, `proper_epi` and `one_sided`).
The chain and orbit statements are immediate order-theoretic
consequences. See also
[PullbackSublocale](../LocaleLean/PullbackSublocale.lean) for `pullback_comp`
and [CoframeMaps](../LocaleLean/SigmaSublocale/CoframeMaps.lean)
for `epi_of_pullback_surjective`.


For constraints on this abundance from additional structure see
[shift-invariant presentations](SHIFT_RECONSTRUCTION.md) and
[reconstruction from the diagram of measured copies](COIN_COPIES.md).
