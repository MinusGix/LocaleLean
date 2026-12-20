# What the region order remembers about finite laws

Let $X$ be **any** σ-frame. Write $L=\mathcal S(X)$ for its regions,
ordered by inclusion. The opposite order $D=L^{\rm op}$ is the frame
of *all* σ-frame congruences, ordered by inclusion of relations.
In particular, bottom in $D$ is the identity congruence and corresponds
to the whole region. For $A\in L$ write $\theta_A$ for the same
element in $D$.

**The σ-frame of observations can be forgotten without losing the
cone of finite laws on those observations.** In fact there is an additive,
total-preserving order isomorphism

$$
 \{\text{finite σ-valuations on } X\}
 \ \cong\
 \{\text{finite continuous valuations on } D\}.
$$

On the right, continuity means preservation of all nonempty directed
joins. On both sides use the **sublaw order**, where $\mu\le\nu$
means $\nu=\mu+\lambda$ for a positive law $\lambda$. Equivalently,
every increment on a comparable pair is at least as large for $\nu$
as for $\mu$. The right side refers only to the abstract region order.
It includes the probability laws as the slice of total one.

No basis, fittedness, faithful law or supply of points is assumed.
For a reconstructed lattice this is another step past reconstruction
of its order. It gives every finite law, its carrier and its full
Boolean price. It does not mark a preferred law or tell us which
regions were originally observable.

## The two directions of extension

Put $O_x=\operatorname{openSub}(x)$ and let $F_x$ be its closed
complement. The canonical σ-frame homomorphism into $D$ sends $x$
to $\theta_{F_x}$. Write $B_\mu$ for the [Boolean price](BOOLEAN_EXTENSION.md)
of a finite law $\mu$, and $m=\mu(1)$. The two problems differ as follows.

| Destination | Formula | Existence |
|---|---|---|
| Continuous valuation on $D$ along $x\mapsto\theta_{F_x}$ | $\widehat\mu(\theta_A)=m-B_\mu(A)$ | Always, uniquely |
| Cocontinuous σ-valuation on $L$ along $x\mapsto O_x$ | $B_\mu(A)=m-\widehat\mu(\theta_A)$ | Exactly under the [continuity test](BOOLEAN_EXTENSION.md#where-continuity-can-fail), then unique |

The mass lost on imposing a congruence is the first formula.
The Boolean price is monotone, modular, finite and continuous on
filtered meets of regions. Subtracting it from the total reverses
order, preserves modularity and turns those meets into directed joins.
Since $B_\mu(F_x)=m-\mu(x)$, the proposed extension works.
The second row additionally needs continuity on **increasing sequences
of regions**. The first row gives no such implication.

This distinguishes the extension suggested in §7 of
[Simpson's paper](mrs.pdf) from the construction on the full congruence
frame. The fitted dual mass used in
[ConditioningHull](../LocaleLean/Integration/ConditioningHull.lean)
is a special case. The identification with all congruences and the
closed congruence map use the σ-frame conventions of
[Madden](kframesm.pdf) and [Manuell](manuell_congruence_frames.pdf).
Here $D$ is the full frame, as opposed to just the σ-subframe generated
by the open and closed congruences.

## Why continuity gives uniqueness

Suppose $\rho$ is any finite σ-valuation on $D$ with the prescribed
restriction. Fix $a=\theta_A$. Restrict to the closed complement of
$a$ in the valuation sense, then restrict to $X$. This gives

$$
 \nu(x)=\rho(a\vee\theta_{F_x})-\rho(a).
$$

This is a positive sublaw of $\mu$. The other summand evaluates to
$\rho(a\wedge\theta_{F_x})$ by modularity. If $A$ identifies $x,y$ then
$A\wedge F_x=A\wedge F_y$, so $\nu$ is carried by $A$. The Boolean
price is the mass of the greatest such sublaw. Hence

$$
 m-\rho(a)=\nu(1)\le B_\mu(A),
 \qquad \widehat\mu(a)\le\rho(a).
$$

Thus the continuous extension is **pointwise least** among all
σ-valuation extensions to $D$. This comparison uses the pointwise
order. Two laws of equal total comparable in the sublaw order must
be equal.

On a complemented pair the two inequalities must be equalities,
since both sums are $m$. Every region is the filtered meet of its
supersets formed by finite Boolean combinations of opens. In $D$ this
is a directed join of complemented elements. If $\rho$ is continuous
it therefore coincides with $\widehat\mu$ everywhere. Additivity
of the Boolean price gives additivity of extension. Restriction and
extension then both preserve sublaws.

A useful purely regional version of the sublaw order is

$$
 \mu\le\nu\quad\Longleftrightarrow\quad
 \forall A\in L,\ B_\mu(A)\le B_\nu(A).
$$

For the reverse implication use
$B_\mu(O_y\wedge F_x)+\mu(x)=\mu(y)$ when $x\le y$.

## Maps, carriers and faithfulness

Let $H:\mathcal S(X)\to\mathcal S(Y)$ preserve finite joins and
arbitrary meets. Precomposition gives a continuous valuation on
the opposite frame. For a finite law $\mu$ on $Y$ the corresponding
law $H_*\mu$ on $X$ satisfies

$$
 (H_*\mu)(x)=B_\mu(H(O_x)),\qquad
 B_{H_*\mu}(A)=B_\mu(H(A)).
$$

The action preserves addition and total mass, and respects composition.
For a σ-locale map it gives ordinary pushforward. No open preservation
is required for the general formula.

The carrier $R_\mu$ is the least region of full Boolean price. Thus

$$
 R_{H_*\mu}\le A \quad\Longleftrightarrow\quad R_\mu\le H(A).
$$

In other words the carrier goes by the direct image, the left adjoint
of $H$. On $D$, $\theta_{R_\mu}$ is the greatest zero of
$\widehat\mu$. In particular **faithfulness** on $X$, meaning strict
increase on every strictly comparable pair, becomes strict positivity
on every nonzero congruence. An isomorphism of region orders therefore
transports faithful finite laws to faithful finite laws.

## Internal probabilities

For a region $A$ let $X/A$ denote the quotient by its congruence.
The following conditions are equivalent.

1. $X/A$ admits a probability σ-valuation.
2. Some probability law on $X$ has carrier contained in $A$.
3. Some finite law on $X$ has $B_\mu(A)>0$.
4. Some continuous probability valuation on $D$ gives $\theta_A$ price zero.

Indeed, descent to the quotient means equality of prices on all
related pairs. A positive Boolean price supplies a nonzero carried
sublaw, which can be normalized. The fourth description uses no
observable family. In particular carrying probability is invariant
under *every* region order isomorphism.

If a region valuation, even of infinite total, charges $A$ a finite
positive amount, $A$ carries probability. Cut by $A$ on the original
opens and normalize. Conversely, if all finite laws have cocontinuous
extensions then any region carrying probability can be given price
one by a probability on the region lattice. The qualification matters
for [the rational chain](EXTENSION_EXAMPLES.md#moving-one-price-on-a-chain).

## Which entire lattices admit extensions?

Call the following property universal extension. Every finite observable
law has a cocontinuous σ-valuation extension to the region lattice.
By [finite patches](POSSIBLE_PRICES.md#gluing-without-a-cover) this is
equivalent to the assertion that **every** σ-valuation on the opens,
including those with infinite total, has an extension preserving
filtered meets with a finite member. There is then a greatest
extension even among those without that continuity requirement. With
a σ-finite observable law the extension satisfying the requirement
is unique.

The property is intrinsic to the region order. For an order
isomorphism the formula for $H_*$ transports the Boolean price.
More strongly, reindexing gives a bijection of the sets of **all**
extensions of corresponding finite laws. Every extension agrees on
complemented elements with the Boolean price, so in the new presentation
it prescribes precisely the new open prices. The inverse reindexing
undoes the construction.

Consequently **one fitted presentation suffices for universal extension
in every presentation**, by Simpson's fitted theorem. The new
presentation can fail fittedness, and taking its ordinary open envelope
can give incorrect prices. The [rational-chain failure](EXTENSION_EXAMPLES.md#moving-one-price-on-a-chain)
precludes any fitted presentation of that region lattice.

### The exact obstruction

Take any increasing sequence of complemented regions $C_n$ with
complements $D_n$. Form

$$
 T=\left(\bigvee_n C_n\right)\wedge\left(\bigwedge_n D_n\right).
$$

Universal extension holds iff **none** of these $T$ carries a
probability of its own. Every such overlap is rare, meaning that
$T\vee Z=1$ forces $Z=1$. It need not be empty. The jump in Boolean
price on the sequence is exactly $B_\mu(T)$. Thus necessity follows
from condition 3 above. For sufficiency it already suffices to test
the [constructible sequences](BOOLEAN_EXTENSION.md#where-continuity-can-fail).
Quantifying over complemented sequences removes the last reference
to the original opens.

Suppose now there is a faithful finite observable law $\eta$, with
no assumption that it extends. Then universal extension is equivalent
to each of the following.

* No rare region carries a probability.
* Every finite observable law has some σ-valuation extension to regions.
* Every region carries probability exactly when it is nonrare.

For necessity of the first condition, add $\eta$ to a putative law
charging a rare region. The sum is faithful. Its Boolean price must
vanish on that region if it extends, contradicting additivity.
Conversely all the overlaps are rare. If every finite law has some
extension, an extension of the faithful reference forces every other
finite extension to equal its Boolean price by the same addition and
cancellation argument. Finally, for a nonrare region the Boolean
price of $\eta$ is positive even before assuming universal extension.

Under these equivalent conditions the σ-finite extension is unique
among **all** σ-valuations. The restriction of each extension to
each finite open is uniquely determined, and the finite opens cover.
The [price classification](POSSIBLE_PRICES.md) for arbitrary total
also applies. Rarity is exactly nullity for the faithful reference,
and no rare region can receive finite positive charge.

## Lean references

All the assertions above are formalized with classical choice.

* [CongruenceLaw](../LocaleLean/Integration/CongruenceLaw.lean) and
  [CongruenceTrace](../LocaleLean/Integration/CongruenceTrace.lean)
  give `congruence_le`, `congruence_unique` and `congruenceIso`.
* [CongruenceTransport](../LocaleLean/Integration/CongruenceTransport.lean)
  and [CarrierTransport](../LocaleLean/Integration/CarrierTransport.lean)
  give `transport_price`, `transportIso`, `carrier_image`,
  `faithful_iff_positive`, `le_iff_prices` and `no_fitted_presentation`.
* [ExtensionTransport](../LocaleLean/Integration/ExtensionTransport.lean)
  gives `extensionEquiv`, `iff_all` and `of_fitted_presentation`.
* [IntrinsicCarriers](../LocaleLean/Integration/IntrinsicCarriers.lean)
  gives `carries_iff_congruence`, `carries_of_charge` and `carries_iff_region`.
* [UniversalCarriers](../LocaleLean/Integration/UniversalCarriers.lean)
  gives `iff_overlaps`, `iff_no_rare`, `iff_existence`, `reference` and
  `unique_sigmaFinite`. See [CarrierTest](../LocaleLean/Integration/CarrierTest.lean)
  and [PrincipalRemainder](../LocaleLean/Integration/PrincipalRemainder.lean)
  for the finite uniqueness argument.
