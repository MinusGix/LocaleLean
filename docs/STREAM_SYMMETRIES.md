# Which maps of streams act on the lattice?

Write $\Omega=2^{\mathbb N}$ for streams, $m$ for the fair law, and
$\mathcal E$ for subsets of countable unions of closed null sets.
A **large** set contains a conull $G_\delta$, equivalently its
complement belongs to $\mathcal E$. Equality modulo $\mathcal E$
means agreement on a large set.

Let $X$ be the random coin logic and $L=S(X)$ its lattice of regions.
For an ordinary $G_\delta$ write $[A]$ for the corresponding region.
[Comparison modulo closed nulls](CLASSICAL_NULLS.md) explains why this
notation is well-defined, including for sets equivalent to a $G_\delta$
modulo $\mathcal E$.

All the classifications on this page are proved in Lean. They apply
also when $L$ is obtained by [reconstruction](NULL_MAPS.md).

## Classification

Call an ordinary function $f:\Omega\to\Omega$ **admissible** if

1. $f^{-1}E\in\mathcal E$ for $E\in\mathcal E$.
2. For every ordinary open $U$, the preimage $f^{-1}U$ is a $G_\delta$
   modulo $\mathcal E$.

It suffices to impose the first clause on closed null sets. In the
second clause the quantifier ranges over **all opens**. The
$G_\delta$ condition on each coordinate separately would leave the
countable union step unjustified.

| Maps of regions | Classical description up to agreement on a large set |
|---|---|
| Coframe endomorphisms | Admissible $f$ |
| Order automorphisms | Admissible $f$ with an admissible two-sided inverse modulo $\mathcal E$ |
| Pullbacks of locale maps | Nonsingular $f$ continuous on some conull $G_\delta$ |
| Pullbacks of locale isomorphisms | Homeomorphisms between conull $G_\delta$ subspaces, nonsingular in both directions |

Nonsingularity means inverse images of outer null sets are outer null.
Each correspondence acts by **inverse image**. In particular
composition reverses the order of the ordinary functions. In every row
there are Borel representatives. Among admissible functions,

$$F_f=F_g\quad\Longleftrightarrow\quad
 f=g\bmod\mathcal E\quad\Longleftrightarrow\quad f=g\quad m\text{-a.e.}$$

Even equality on the exact null tests suffices for this conclusion.
The restriction to admissible functions matters. A change on an
arbitrary null set can destroy admissibility.

### Proof

A coframe map preserves arbitrary meets and finite joins. It therefore
preserves complements. Every complemented region has a $G_\delta$
presentation. Choose one for the image of each positive bit test and
read its indicator as the corresponding output bit. These countably
many Borel choices give $f$. Using complements, finite intersections
and countable meets, one obtains

$$F([A])=[f^{-1}A]$$

for every $G_\delta$ presentation. For the step from cylinders to opens,
write the **closed complement** as a countable intersection of clopens.
A closed null represents bottom, which proves the first clause of
admissibility. The image of an open is complemented, giving the second.

Conversely, preimages under an admissible function descend to the
ordered $G_\delta$ quotient and preserve countable intersections. On
an open and its complement their values are complementary. In
particular, the image assigned to the complement of a countable open
union is the meet of the assigned complements. This is exactly the
local join law needed to extend the assignment to a coframe map. Use
the meet over all open supersets to perform that extension.

The two notions of equality agree here because complemented regions
are separated by their ordinary representatives **up to almost sure
equality**. Indeed, a complemented difference of measure zero is
bottom by faithfulness. Apply this to each bit, then intersect the
countably many large sets of agreement. The proof does not identify
all $G_\delta$ tests modulo ordinary null sets. Such an identification
would collapse every exact exception to bottom.

For automorphisms, represent the inverse coframe map as well and use
the equality test on the two composites. Conversely a reversible pair
induces mutually inverse coframe maps. Admissibility already implies
nonsingularity via the action on null regions.

Lean sources in `CantorSpace.ClosedNull` are
[StreamAction](../LocaleLean/Integration/StreamAction.lean)
(`coframe_borel`, `exists_borel`),
[StreamMaps](../LocaleLean/Integration/StreamMaps.lean)
(`admissible_iff`, `Pulls.eq_on_exact_iff`),
[StreamSymmetries](../LocaleLean/Integration/StreamSymmetries.lean)
(`reversible_iff`) and
[StreamFaithful](../LocaleLean/Integration/StreamFaithful.lean)
(`Pulls.eq_ae_iff`).

## Continuity on closed pieces

Here is an equivalent test that only uses ordinary closed sets.

**A function acts by a coframe map iff** there is a conull $G_\delta$
set $D$ covered by countably many relatively closed sets on each of
which the function is continuous, and
$$m(f^{-1}K)=0\qquad\text{for every closed }K\text{ with }m(K)=0.$$
Use outer measure, with no measurability assumption on the function.
The test on closed nulls upgrades automatically to nonsingularity
on all outer nulls and preservation of $\mathcal E$ by inverse image.

For necessity, apply the [closed partition theorem](PIECEWISE_MAPS.md)
to the coframe map. Each closed piece has an ordinary closed
representative $C_i$, since every observable open is the image of
an ordinary open. The complements have meet zero, so
$\Omega\setminus\bigcup_i C_i$ belongs to $\mathcal E$. On each
piece the inverse image of each bit value agrees with a relatively
open set modulo $\mathcal E$. There are only countably many such
comparisons. Make them hold simultaneously on one conull $G_\delta$
contained in the union. This gives continuity on every $D\cap C_i$.
Nonsingularity already follows from the action on null regions.

Conversely, on $D$ the inverse image of any closed set is a countable
union of relatively closed sets, hence agrees with an $F_\sigma$
modulo $\mathcal E$. Taking complements gives the required $G_\delta$
property on opens. For a closed null set the $F_\sigma$ representative
has mass zero by the numerical hypothesis. Each of its closed terms
must then have mass zero, so the entire inverse image belongs to
$\mathcal E$. This is the step at which the numerical test suffices.

See [StreamPatches](../LocaleLean/Integration/StreamPatches.lean)
(`Pulls.visible_iff`, `Pulls.piecewise`) and
[StreamPiecewise](../LocaleLean/Integration/StreamPiecewise.lean)
(`piecewise_gdelta`, `piecewise_iff`, `coframe_map_iff`).
The resemblance to classical piecewise continuity theorems should
be read with care. The domain here can be reduced by an element of
$\mathcal E$, and the preimage conditions are modulo this ideal.

## When the original opens are preserved

For admissible $f$, the forward action $F_f$ takes opens to opens iff
$f$ is continuous on some large subspace. One direction follows by
writing relatively open sets as intersections with ordinary opens.
For the other, choose ordinary open representatives for the preimages
of the two values of each bit. On their common large set of agreement
every coordinate is continuous. Conversely, for a nonsingular function
this continuity condition implies admissibility, since a closed null
pulls back to a closed set modulo $\mathcal E$, necessarily of mass zero.

For an automorphism with representatives $f,g$ in the two directions,
**setwise equality** of the observable family requires this continuity
in both directions. One can then arrange actual inverse
homeomorphisms. Start with conull $G_\delta$ sets of continuity and
of validity of the inverse identities. Restrict each domain further
to points landing in the opposite domain. The resulting domains are
still conull by nonsingularity and still $G_\delta$ by relative
continuity. The inverse identities make them match exactly.

See [StreamContinuity](../LocaleLean/Integration/StreamContinuity.lean)
(`large_iff`, `Represents.family_iff`),
[StreamMaps](../LocaleLean/Integration/StreamMaps.lean)
(`locale_map_iff`) and
[StreamHomeomorphism](../LocaleLean/Integration/StreamHomeomorphism.lean)
(`homeomorphism_iff`, `SigmaSublocale.logic_iso_iff`).

The two continuity requirements are independent of invertibility
of the action. A [one-sided example](REGULAR_PRESENTATIONS.md#an-invertible-action-with-only-one-direction-observable)
preserves the fair price everywhere and sends the observable family
strictly inside itself. One representative is continuous on a conull
$G_\delta$ domain. No such domain exists for its inverse. See
[OneSidedSymmetry.lean](../LocaleLean/Integration/OneSidedSymmetry.lean),
`strict_image`, `proper_epi` and `one_sided`.

## Finite laws

There is a bijection

$$\{\text{finite σ-valuations }\nu\text{ on }X\}
 \simeq\{\text{finite Borel measures }\rho\text{ on }\Omega:
                \rho\ll m\}.$$

It is characterized by $\nu(qU)=\rho(U)$ for ordinary opens $U$,
where $q$ is the random quotient. It preserves total mass and order.
More precisely, for corresponding pairs $(\nu,\rho)$ and $(\eta,\tau)$,

* $\nu^*([A])=\rho(A)$ for every represented $A$, using outer measure.
* $\nu\le\eta$ on opens iff $\rho\le\tau$ as measures.
* $\mathrm{Ran}(\nu)\le\mathrm{Ran}(\eta)$ iff $\rho\ll\tau$.
* $\nu$ is faithful iff $m\ll\rho$.
* For a Borel admissible $f$, transporting $\nu$ by the inverse-image
  action corresponds to the ordinary pushforward $f_*\rho$.

Thus a Borel representative preserves **every region price** for the
fair law iff it is measure preserving. More generally, if it represents
an automorphism, $\nu^*(F_f Z)=\eta^*(Z)$ for every region $Z$ iff
$f_*\rho=\tau$. An arbitrary region need not have a representative
$A$. The transport statement on all regions uses cocontinuity.

To construct the ordinary measure from a valuation, assign each compact
$K$ the value $\nu^*([K])$. This is a finite content by modularity and
the $G_\delta$ comparison. Extend it using Mathlib's content
construction. Agreement on clopens gives agreement on every open by
the countable clopen basis. Absolute continuity follows from the
uniform small-price estimate for laws with ordered random parts.
In the reverse direction a dominated measure identifies the opens
identified by the random quotient. Uniqueness follows from generation
by ordinary opens on one side and surjectivity of $q$ on the other.

See [StreamContent](../LocaleLean/Integration/StreamContent.lean)
(`matches_ordinary`) and
[StreamLaws](../LocaleLean/Integration/StreamLaws.lean)
(`finiteLaws`, `Matches.mass`, `Matches.ran_le_iff`, `Matches.push`,
`Matches.transport_iff`). For what extra numerical data can select
a particular observable family, see [two prices](PRICE_RECONSTRUCTION.md).
