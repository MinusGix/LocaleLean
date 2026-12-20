# A classification by one monoid acting on sets

Take the order $Q$ of exact fair-coin exceptions with
[one named shift](SHIFT_RECONSTRUCTION.md). These determine a single
monoid $M$ of functions $Q\to Q$. The following is an equivalent
description of **all regular pointless σ-frames carrying a faithful
probability**, of arbitrary basis size.

| Measured logic | Description using $M$ |
|---|---|
| Object | A nonempty right $M$-set in which each orbit map $M\to I$ is injective and every countable family lies in a single orbit |
| Price-preserving σ-frame homomorphism | Equivariant function |
| Measured isomorphism | Equivariant bijection |
| Countably based object | One orbit, hence a copy of the regular right action on $M$ |

Here *orbit* means $iM=\{i\cdot t:t\in M\}$. An orbit need not
contain every other orbit that intersects it. Multiplication is function
composition, $tu=t\circ u$. There is no numerical parameter attached to
the set $I$. The action retains information about the chosen probability.
Changing that probability can change which copies and actions are present.

The object and map correspondences, preservation of composition and
identities, and both directions of the isomorphism criterion are checked
in Lean. The categorical equivalence is their ordinary mathematical
interpretation. The last row follows by combining the orbit order with
[the terminal copy criterion](COIN_COPIES.md#why-copies-cover).

## How to read the monoid

Form the completed region order $W$ from $Q$, and from the shift read
the distinguished observable opens $U$ and unique invariant probability
$r$ as in [shift reconstruction](SHIFT_RECONSTRUCTION.md#the-order-formula).
Use the [four intrinsic tests](NULL_MAPS.md) for a function $t:Q\to Q$
to extend to a coframe map $T$ on $W$. Require in addition
$$
             T[U]\subseteq U,\qquad rT=r.
$$
This is the test for $t\in M$. Because observable pullbacks on the
coin are characterized by the first inclusion, $t$ comes from a
unique measured endomorphism $\widehat t:X\to X$ of the coin logic.
Price preservation on all regions is equivalent here to preservation
on opens. The assignment preserves identity and composition. In
particular $M$ is left cancellative, since measured endomorphisms of
the faithful logic are injective.

See [MeasuredArrow](../LocaleLean/Integration/MeasuredArrow.lean)
(`CoinSystem.allowed_iff`) and
[ExceptionMonoid](../LocaleLean/Integration/ExceptionMonoid.lean)
(`Transition.read_mul` and `Transition.cancel`).

## The set of copies

For a logic $(Y,\nu)$ take all measured copies $j:X\to Y$.
The right action is $j\cdot t=j\widehat t$. The map $t\mapsto j\cdot t$
is injective by cancellation. Range inclusion $i\le j$ is equivalent
to $i\in jM$ since any inclusion factors through a unique measured
transition. By [the copy theorem](COIN_COPIES.md) every countable
family of copies admits a common upper copy.

Conversely start with an action satisfying the two conditions.
Set $i\le j$ iff $i=j\cdot t$ for some $t$. By injectivity such a $t$
is unique and gives the arrow from $i$ to $j$. The action axioms give
identities and composition. The countable orbit requirement gives
countable directedness. Each $j,t$ has exactly one such $i$, namely
$j\cdot t$. The [full diagram theorem](DIAGRAM_RECOGNITION.md)
now produces a measured logic with exactly this set of copies.
The identifying bijection is equivariant.

See [ActionDiagram](../LocaleLean/Integration/ActionDiagram.lean)
and [ActionRecognition](../LocaleLean/Integration/ActionRecognition.lean)
(`CopyAction.criterion`).

## Recovering maps

A measured σ-frame map $f:Y\to Z$ sends $j$ to $f j$.
Conversely let $g$ be any equivariant function from the copies in $Y$
to those in $Z$. Define
$$
             f(j(x))=g(j)(x).
$$
Any two presentations of the same argument admit a common refinement.
Equivariance gives the required agreement at that refinement. Every
sequence of arguments lies in a common copy, so the resulting map
preserves countable joins. The other homomorphism laws and prices
follow inside copies. Coverage makes the map unique. Only $Y$ needs
to be covered for this argument. Equivariance gives injectivity already
at the level of sets, since distinct elements of a common orbit have
distinct labels there and at the target orbit. For a bijection,
apply the construction also to its inverse.

See [ActionMaps](../LocaleLean/Integration/ActionMaps.lean)
(`from_action`, `mapEquiv`, `post_identity` and `post_comp`)
and [ActionIsomorphism](../LocaleLean/Integration/ActionIsomorphism.lean)
(`action_iso` and `classification`).

The use of a set of maps out of a fixed object with the action by
precomposition is the standard restricted Yoneda construction. The
content here is identifying the one object, recovering its monoid on
exceptions, verifying coverage and proving this description of the
essential image. No historical priority claim is intended.
