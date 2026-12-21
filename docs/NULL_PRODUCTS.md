# Products visible above null parts

On the random coin, let $Y$ be any nonempty exact null region.

* For each infinite $\lambda\le\mathfrak c$ there is $0<K<Y$ such
  that $[K,Y]$ is a product of $\lambda$ nontrivial region lattices.
  Its bottom requires exactly $\lambda$ [tests](TEST_SPECTRUM.md).
  The coinitial type of the order $Q(K)$ of exact null supersets
  is that of the countable subsets of $\lambda$ under inclusion.
  One can require $K$ to contain a nonzero exact region.
* At size $\mathfrak c$ one can instead require that $K$ have **no**
  nonzero exact part. In fact above any prescribed such part of $Y$
  the other such parts include a copy of the powerset of the reals
  on which both counts are constantly $\mathfrak c$. The copy lies
  above a single common product bottom.
* There are $\mathfrak c$ pairwise disjoint nonzero closed cuts of
  $Y$ whose join equals $Y$, while a nonzero subregion of $Y$
  misses every one of them.

The term **closed cut of $Y$** means $Y\wedge C$ with $C$ ambient
closed. The disjointness is asserted inside $Y$. The results are
formalized. The argument starts with an arbitrary coframe.

## How disjoint cuts give a product

Let $a_i$ be complemented regions and suppose the $Y_i=Y\wedge a_i$
are nonzero and pairwise disjoint. Put

$$
 K=Y\wedge\bigwedge_i a_i^c,\qquad
 K_S=Y\wedge\bigwedge_{i\in S}a_i^c .
$$

There is an order isomorphism with explicit inverse

$$
  [K,Y]\simeq\prod_i[0,Y_i],\qquad
  x\mapsto(x\wedge a_i)_i,\qquad
  (x_i)\mapsto K\vee\bigvee_i x_i .
$$

If $x\wedge a_i\le y$ for every $i$, then $x\le y\vee a_i^c$
for every $i$. Take meets and use the coframe law. Intersect
with $Y$ to get $x\le y\vee K=y$ in the interval. Conversely
each coordinate of the proposed inverse is the prescribed one.
All the other terms lie below $a_i^c$. This proof does not require
a general intersection to distribute over the join.

The formula gives $Y_i\le K_S$ iff $i\notin S$. In particular
$S\mapsto K_{I\setminus S}$ embeds the powerset of the index set
in $[0,Y]$. For every $Z\ge K$ define
$D(Z)=\{i:Y_i\nleq Z\}$. Then

$$
          K_S\le Z\quad\Longleftrightarrow\quad D(Z)\subseteq S,
          \qquad D(K_S)=S .
$$

### Test size at an arbitrary point

Write $M_\kappa$ for the [meet witness condition](TEST_SPECTRUM.md).
In any product of bounded posets and for any infinite $\kappa$,

$$
 M_\kappa(x)\quad\Longleftrightarrow\quad
 |\{i:x_i\ne1_i\}|\le\kappa\quad\text{and}\quad
 \forall i,\ M_\kappa(x_i).
$$

For necessity test one coordinate at a time. To count non-top
coordinates take a family with one constraint per such index,
setting just that coordinate to $x_i$. Every one is needed.
For sufficiency take witnesses separately on each non-top coordinate
and combine them. The number of required constraints is at most
$\kappa\cdot\kappa=\kappa$. In coordinates where $x_i$ is top,
nothing needs testing.

In the region lattice of any σ-frame every lower interval has
countable witnesses at zero. Thus $[K,Y]$ has the bottom bound
$\kappa$ precisely when $|I|\le\kappa$. It is a
[region lattice of a σ-frame](INTERVALS.md) iff $I$ is countable.
In particular $K\ne0$ for uncountable $I$. More generally for
$x\in[K,Y]$ the relative bound at $x$ is the bound on $|D(x)|$
together with the bounds in the coordinate intervals. If $Y$ is
exact these relative bounds agree with the absolute bounds.

### What happens to exact supersets?

Suppose the σ-frame is fitted and $Y$ is exact. Inside $[K,Y]$,
the exact regions are **precisely** the tuples of exact regions
of the individual $Y_i$ which are top off a countable set.
Each $Y_i$ is exact, so exactness on a component here means
ambient exactness. This is the countable case of the product
formula.

More generally every exact $Z\ge K$, even outside $[K,Y]$, has
countable $D(Z)$ by applying the bound to $Z\wedge Y$.
Also $K_S$ is exact iff $S$ is countable. If $Y$ is null then
$S\mapsto K_S$ embeds $[I]^{\le\omega}$ cofinally into
$Q(K)^{\mathrm{op}}$, and $Z\mapsto D(Z)$ is its left adjoint.
The earlier equivalence describes the least such refinement of $Z$.
In particular this proves equality of cofinalities and both Tukey
comparisons.

## Getting a cover and preserving prescribed parts

Now assume a countable basis and generation by clopens. Suppose
$Y$ is a nonzero rare countable meet of regular regions. This includes
every nonzero exact null region for a faithful finite law. The next
construction is independent of any law.

Take $T\le Y$ [rare at $Y$](INTERNAL_RARITY.md). The
[branching lemma](RARE_BRANCHING.md) gives continuum many disjoint
closed cuts of $Y$ with ambient cutting regions disjoint from $T$.
Enlarge the family maximally among these by taking unions of chains.
It still has cardinality $\mathfrak c$ since the countable basis
codes every open by a real.

The residual part $K$ of the enlarged family is rare at $Y$.
Indeed, any nonempty complemented cut $Y\wedge a$ inside $K$
would admit a nonempty closed subcut still missing $T$. To see
this use $Y\nleq T\vee a^c$ and choose an open region above
$T\vee a^c$ missing some of $Y$, by fittedness. Its complement
gives the subcut. Maximality rules this out.

For every such family of complemented cuts,

$$
             K\text{ rare at }Y\quad\Longleftrightarrow\quad
             \bigvee_i Y_i=Y .
$$

In one direction use $Y\le K\vee\bigvee_iY_i$ from the product
formula and cancel the rare part. In the other direction, if
$Y\le K\vee V$, intersect with $a_i$ to obtain $Y_i\le V$ and
then take joins. Thus the maximal family covers. No proper subfamily
does, as the omitted cut witnesses. In particular we have

$$
       \bigvee_i(K\wedge Y_i)=0<K=K\wedge\bigvee_iY_i .
$$

This also proves [internal reconstruction without a law](INTERNAL_RARITY.md).
A nonempty cut of $Y$ cannot admit countable subcovers. Any part
of $Y$ admitting countable subcovers is therefore rare at $Y$,
because the property passes to complemented cuts. Such parts
generate by the countable basis. The internal rare parts form
a lower σ-ideal by branching, so the bounded-join proof applies.
They cover $Y$, whence every one admits a strict enlargement in
the ideal. Applying the maximal construction to this enlargement
ensures $T<K$.

## The two kinds of examples

**Leave one coordinate in the residual part.** If $Y$ is exact and
null, retain just $\lambda$ members of the family, omitting at least
one index even for $\lambda=\mathfrak c$. The new residual part
contains that whole nonzero exact cut. The unrestricted product
formula and the count of exact supersets give the first assertion.

**Use the whole family.** If the cuts cover, a region $A$ is rare
at $Y$ exactly when $A\wedge a_i$ is rare at $Y_i$ for every $i$.
For the reverse implication apply the individual cancellations
to $Y\le A\vee V$ and then take joins. Consequently the internally
rare parts in $[K,Y]$ form a product of the internally rare ideals
of the factors. Each factor admits a nonzero such part. Independently
choosing that part or zero in each coordinate embeds the powerset
of the reals.

Every one of these $A$ misses some of every $Y_i$. The support
bound therefore forces at least continuum many tests. The countable
basis and fittedness give the reverse inequality. In fact on a
null $Y$, for each $i$ choose an exact null superset $q_i$ of $A$
missing some of $Y_i$. Any exact superset of $A$ refines only
countably many $q_i$ since it lies above $K$. These are the
[Tukey witnesses](TEST_SPECTRUM.md) for maximal coinitial type.
Finally on an exact rare $Y$, rarity of $A$ at $Y$ is equivalent
to having no nonzero exact part. One direction uses the countable
test vanishing theorem. The other uses that every complemented
cut of $Y$ is exact.

## Lean sources

* [CutProduct](../LocaleLean/Integration/CutProduct.lean),
  [CutWidth](../LocaleLean/Integration/CutWidth.lean),
  [CutSpectrum](../LocaleLean/Integration/CutSpectrum.lean),
  [CutSupport](../LocaleLean/Integration/CutSupport.lean),
  [ExactProduct](../LocaleLean/Integration/ExactProduct.lean)
  and [CofinalSupports](../LocaleLean/Integration/CofinalSupports.lean).
* [MaximalCuts](../LocaleLean/Integration/MaximalCuts.lean),
  [ClosedFamilies](../LocaleLean/Integration/ClosedFamilies.lean),
  [LargeCovers](../LocaleLean/Integration/LargeCovers.lean),
  [RareTestCriterion](../LocaleLean/Integration/RareTestCriterion.lean)
  and [IntrinsicRareRecovery](../LocaleLean/Integration/IntrinsicRareRecovery.lean).
* [RareProduct](../LocaleLean/Integration/RareProduct.lean),
  [RareProducts](../LocaleLean/Integration/RareProducts.lean),
  [MaximalTestSize](../LocaleLean/Integration/MaximalTestSize.lean)
  and [RealizedTestSizes](../LocaleLean/Integration/RealizedTestSizes.lean).
  The last two use σ-frames in `Type` for the cardinal arithmetic.
