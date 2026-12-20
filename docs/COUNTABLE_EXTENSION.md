# Countable selection, rarity and extension

Let $X$ be a σ-frame and $L=\mathcal S(X)$ its coframe of regions.
A region is **rare** if $A\vee Z=1$ implies $Z=1$. Write $A^*$ for
the least $Z$ such that $A\vee Z=1$. This is co-Heyting negation,
written `￢A` in Lean. A region is complemented when it has a disjoint
supplement. Every region is a meet of complemented regions.

**Selection hypothesis.** The Boolean algebra of complemented regions
satisfies the countable chain condition. This means every disjoint
family of nonempty complemented regions is countable. It is intrinsic
to $L$. The hypothesis holds if $X$ carries a faithful finite law,
whether or not that law extends.

Under this hypothesis the following statements are equivalent for
**each** finite law $\mu$ on $X$.

1. Some σ-valuation on $L$ agrees with $\mu$ on opens.
2. Exactly one does, and it preserves all nonempty filtered meets.
3. The Boolean price $B_\mu$ vanishes on all rare regions.
4. $B_\mu(A)=B_\mu(A^{**})$ for every $A$.
5. $\mu$ passes the [Boolean extension test](BOOLEAN_EXTENSION.md).

When these hold, the extension is $B_\mu$. Moreover **one finite
law generates the entire extendible class** under absolute continuity.
It can be zero, as on the densely ordered chain of lower rays.

This is a selection hypothesis for extension. The
[criterion on bounded-join ideals](NULL_CRITERION.md) concerns
reconstructing the lattice itself. Countable selection here applies
to complemented families. It would be false for arbitrary families
even in the random coin example, where null regions join to top
but no countably many do.

## The order-theoretic argument

The following three conditions are equivalent in any coframe
separated from above by its complemented elements.

* The complemented elements satisfy the countable chain condition.
* Every family of complemented elements has a countable subfamily
  with the same join.
* Every cover of top by complemented elements has a countable
  subcover.

For the first implication choose a maximal disjoint family of
nonzero complemented elements each lying below some member of the
original family. It is countable. If its join missed a part of an
original member, a complemented upper bound of the join would still
miss that part. Intersect the original member with the complement of
the bound to contradict maximality. Pick the corresponding original
members. For the converse complete a disjoint family to a maximal one.
Its join is top by the same separation argument. Any cover of top
extracted from it must include every nonzero member, since the other
members are all below its complement.

For a faithful finite law $\eta$, restrictions to disjoint nonempty
complemented regions are distinct pairwise singular sublaws of $\eta$.
Their carriers are the regions themselves. Hence countability follows
from the [overlap bound](REFERENCE_CALIBRATION.md#how-many-references).
The selection theorem also implies that every σ-ideal of opens is
principal. Select countably many $O_x$ with the same join as all opens
in the ideal and take the countable join of those $x$ in $X$.

## What the regular part remembers

In every such coframe

$$
 A^*=\bigvee\{C:C\text{ complemented},\ C\wedge A=0\},
 \qquad
 A^{**}=\bigvee\{C:C\text{ complemented},\ C\le A\}.
$$

For the first formula each term lies below $A^*$. The join together
with $A$ must cover top. Otherwise a proper complemented upper bound
would have nonzero complement disjoint from $A$ and already included
in the join. The second formula follows by applying the first twice,
using $C\le A^{**}\iff C\le A$ for complemented $C$.
In particular $A$ is rare exactly when $A^{**}=0$, or equivalently
when it has no nonzero complemented subregion.

Under countable selection, both displayed joins reduce to sequences.
Rarity now has the following cover test. There are countably many
complemented regions disjoint from $A$ whose join is top. This is
consistent with $A$ being nonempty.

## Why every extension is forced

Let $\rho$ be any extension of the finite law $\mu$. Fix $A$ and
write $A^*=\bigvee_n D_n$ with $D_n$ complemented and disjoint from
$A$. Write $C_n$ for their complements. Then

$$
 A\le C=\bigwedge_n C_n,\qquad
 B_\mu(C)+\rho(A^*)=\mu(1).
$$

The second identity is the
[complement cost formula](../LocaleLean/Integration/CarrierTest.lean).
It uses only agreement on complemented elements, countable continuity
of $\rho$ on increasing finite joins, and filtered continuity of the
Boolean price. Since $\rho\le B_\mu$ and $A\vee A^*=1$,

$$
 \mu(1)\le \rho(A)+\rho(A^*)
 \le B_\mu(A)+\rho(A^*)\le B_\mu(C)+\rho(A^*)=\mu(1).
$$

Cancel the finite common term. This proves uniqueness and identifies
the extension. It also gives $B_\mu(A)=0$ when $A^*=1$. Conversely
vanishing on rare regions kills all the
[overlaps responsible for jumps](CONGRUENCE_LAWS.md#the-exact-obstruction).
Finally $(A^{**})^*=A^*$ gives the regular-part identity. Its converse
follows by testing rare $A$.

In particular, **every** finite region law is cocontinuous in this
setting. Its value at $A$ is determined by the complemented elements
below $A$. Take increasing finite joins of a sequence of them with
join $A^{**}$. The argument has used no continuity of $\rho$ on
arbitrary filtered meets as an input.

## The largest extendible carrier

Write $K_\mu$ for the least region of full Boolean price. If $\mu$
extends, its carrier is regular by the preceding identity. For such
a $\mu$ and any finite $\nu$,

$$
 \mu\ll\nu \iff K_\mu\le K_\nu .
$$

The forward implication holds on every σ-frame by the
[series theorem](LEBESGUE_DECOMPOSITION.md). For the converse suppose
$B_\nu(A)=0$. The region $A$ is rare relative to $K_\nu$, meaning
$K_\nu\le A\vee Z$ forces $K_\nu\le Z$. Hence $A\wedge K_\nu$ is
absolutely rare. Its $\mu$-price vanishes, and that price equals
$B_\mu(A)$ by the carrier inclusion.

Consider all complemented regions below carriers of extendible laws.
Their join is the join of those carriers, by regularity. Select a
countable family with the same join. For each selected region pick
one witnessing law. A strictly positive reweighting with finite sum
gives a law $\eta$ whose carrier is this whole join. It still vanishes
on rare regions. Thus $\eta$ extends and

$$
 \mu\text{ extends}\ \iff\ \mu\ll\eta .
$$

The reverse implication uses the same rare-region test. The generator
is unique up to mutual absolute continuity, and its carrier is unique.

## The order of faithful laws

Suppose $X$ has at least one faithful finite law. Order classes of
finite laws by absolute continuity, identifying mutually absolutely
continuous laws. Keep the faithful classes. The following table
describes the resulting order.

| Order property | Equivalent measure property |
|---|---|
| A particular faithful class is least | Its laws admit extensions |
| A faithful class is greatest | Its laws [control](REFERENCE_CALIBRATION.md) every finite law |
| There is only one faithful class | Every finite law extends |
| An arbitrary finite law lies below every faithful class | That law extends |

The key extra identity is

$$
 \{A:A\text{ rare}\}=
 \bigcup_{\lambda\ \mathrm{faithful}}\{A:B_\lambda(A)=0\}.
$$

A zero of a faithful law is rare by modularity. Conversely start with
a faithful law $\lambda$ and remove $\lambda|A$. The remainder has
zero price at $A$. Its carrier together with $A$ covers top. Hence
rarity makes the remainder faithful. This argument does not assume
$\lambda$ extends. The identity and the preceding theorem give the
first and last rows. For the second, any finite law $\nu$ is a sublaw
of the faithful sum $\nu+\lambda$. These facts give the third row as
well. With universal extension, absolute continuity of arbitrary finite
laws is exactly carrier inclusion. The converse also follows by testing
faithful laws.

The order can lack a least or greatest class. On the lower rays there
is a faithful law and every finite region law is zero. Hence there is
no least faithful class. The point family also rules out a greatest
one. On the [tails](TAIL_PRICES.md), a mixture of the ordinary point
masses with every weight positive is faithful and extends. Giving
positive weight also to the limit point produces a faithful control
law that does not extend.

## Removing the obstruction from a given law

Under the selection hypothesis the greatest extendible sublaw $G\mu$
is given on **all** regions by

$$
 B_{G\mu}(A)=B_\mu(A)-\sup_{R\ \mathrm{rare}} B_\mu(A\wedge R).
$$

It is also the absolutely continuous summand relative to the generator
$\eta$ above. The removed amount is the supremum over rare subregions
of $A$. This is an exact formula even when the supremum is not attained.

For **arbitrary** σ-frames the greatest sublaw admitting a
**cocontinuous** extension always exists. In the formula replace rare
regions by finite joins, including the empty one, of overlaps
$(\bigvee_n C_n)\wedge(\bigwedge_n D_n)$ for increasing complemented
$C_n$ with complements $D_n$. Vanishing on these finite joins is
exactly the Boolean extension criterion.

Both formulas follow from the same construction. For each forbidden
region $R$ take $\mu-\mu|R$, the greatest sublaw vanishing on $R$.
These form a filtered family because the forbidden regions are
closed under finite joins. Take the filtered infimum in the cone.
Prices pass through this infimum, giving the displayed subtraction.
This uses neither a reference measure nor an assumption that the
forbidden regions are closed under countable joins.

For laws of infinite mass see [the joint classification](RESIDUAL_PRICES.md).

## Lean references

* [ComplementedSelection](../LocaleLean/Integration/ComplementedSelection.lean)
  and [RegularKernel](../LocaleLean/Integration/RegularKernel.lean) give
  `ComplementedBasis.ccc_iff_top`, `ComplementedCCC.select`, `hnot`,
  `double`, `regular_le`, `supplement` and `rare_iff`.
* [CountableExtension](../LocaleLean/Integration/CountableExtension.lean)
  gives `complemented_ccc`, `forced_sum`, `forced`, `unique_iff_rare`,
  `ac_of_extension` and `common_iff_unique`.
* [FaithfulClasses](../LocaleLean/Integration/FaithfulClasses.lean)
  gives `rare_iff_faithful_zero`, `least_iff_extension`, `greatest_iff`,
  `universal_iff_faithful_ac` and `universal_iff_carrier`.
* [ExtendibleBand](../LocaleLean/Integration/ExtendibleBand.lean)
  gives `boolean_iff_regular`, `greatest_extendible_carrier`,
  `extendible_generator` and `faithful_generator`.
* [ExtensionProjection](../LocaleLean/Integration/ExtensionProjection.lean)
  gives `avoid_regions`, `extension_projection`, `rare_projection` and
  `projection_eq_ac`.

The exact tests and constructions are checked in Lean. The descriptions
of the least and greatest classes use the preorder directly. The two
example comparisons combine the component theorems.
