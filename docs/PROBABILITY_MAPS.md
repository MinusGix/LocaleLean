# Which maps of probabilities come from σ-locale maps?

Use [probability spaces with a midpoint operation and a zero-agreement
relation](MIXTURE_RECONSTRUCTION.md). Let $X,Y$ be σ-frames admitting
faithful finite laws. Write $D_X,D_Y$ for all their probability
σ-valuations and $m$ for fair mixing. A σ-locale map has inverse
image $g:Y\to X$ preserving top, finite meets and countable joins,
including the empty join. It pushes laws forward by $p\mapsto p\circ g$.

**Map theorem.** A function $K:D_X\to D_Y$ comes from such a map
iff all three tests pass.

1. **Midpoints.** $K(m(p,q))=m(Kp,Kq)$.
2. **Zero agreement.** $p\sim_X q$ implies $Kp\sim_Y Kq$.
3. **Lifting.** Whenever $Kp=m(a,b)$ there are $q,r$ with
   $p=m(q,r)$, $Kq=a$ and $Kr=b$.

The map $g$ is unique. Conversely every $g$ acts on the probabilities,
and the actions respect composition. Thus the construction is fully
faithful with these morphisms. All three tests are expressed in
the given algebra and relation. They never quantify over opens.

For **isomorphisms** one only needs a bijection preserving midpoints
and preserving and reflecting the relation. The inverse preserves
midpoints too, so every split lifts. Dropping reflection is unsafe
when an observable family can be sent strictly into itself.

A constant map with value a nontrivial fair mixture preserves both
midpoints and zero agreement. It cannot lift the specified split
into distinct components. This is a simple example of extra randomness.

## Why the three tests suffice

For $y\in Y$, consider $W=\{p:Kp(y)=0\}$. Conditions 1 and 2 make
$W$ a saturated face closed under countable mixtures. By the
[face characterization](MIXTURE_RECONSTRUCTION.md#the-face-characterization)
there is a unique $g(y)$ with $W=Z_{g(y)}$.

Condition 3 can be iterated along any finite branch. If $Kp$ has
a component assigning zero to $y$, then $p$ has a component assigning
zero to $g(y)$. Thus certainty for $g(y)$ implies certainty for $y$
after applying $K$. The score $p\mapsto Kp(y)$ is midpoint-affine,
vanishes on the required zero set and equals one on the required
certainty set. The [uniqueness of that score](MIXTURE_RECONSTRUCTION.md#certainty)
gives the numerical identity

$$
 Kp(y)=p(g(y)).
$$

Equality of zero sets separates opens. Every law vanishes on a countable
join exactly when it vanishes on every term. These facts give countable
join preservation, and the prices of bottom and top give the two
bounds. Finally modularity on both sides gives

$$
 p(g(y)\wedge g(z))+p(g(y)\vee g(z))
 =p(g(y\wedge z))+p(g(y\vee z)).
$$

The join prices agree and are finite. Cancellation and separation
give binary meet preservation.

This proves a second test. It suffices to preserve midpoints, take
reconstructed zero sets back to reconstructed zero sets and preserve
certainty for each such inverse image. That version uses only the
[exact representation hypotheses](MIXTURE_RECONSTRUCTION.md#exact-hypotheses-for-the-formula)
for the zero sets, along with the splitting and separation properties
of the laws. Existence of a faithful finite law supplies these and
the stronger face description.

## Why every split lifts

The stronger result is an interval identity for all finite laws
and every σ-frame homomorphism $g:Y\to X$. No faithfulness or
countability hypothesis is needed here.

$$
 \{\tau\circ g:0\le\tau\le\mu\}
 =\{\nu:0\le\nu\le\mu\circ g\}.
$$

Use the sublaw order, comparing **increments** on nested pairs.
The pointwise order on opens would lose the estimates on differences.

**Finite constraints.** Given $\nu\le\mu\circ g$, prescribe the total
of $\tau$ and its values at $g(y)$ for finitely many $y$.
With the total alone, scale $\mu$ down to the desired mass. For the
induction step split $\mu$ along $g(y)$ and $\nu$ along $y$ into the
open restriction and its closed complement. Both splittings commute
with pushforward and preserve the sublaw order. Solve the remaining
constraints separately in each half and add the answers. Agreement
on the new test follows from the prescribed totals. The open part
is carried by the test and the closed part vanishes on it.

**Compactness.** View the interval $[0,\mu]$ inside
$[0,\infty]^X$ with the product topology. It is defined by the closed
conditions of monotonicity, modularity, value zero at bottom and

$$
 f(b)+\mu(a)\le\mu(b)+f(a)\qquad(a\le b).
$$

Indeed the conditions force finiteness and countable continuity. If
$a_n\uparrow b$, take the supremum on the left and use the common
upper bound $\mu(b)+\sup_n f(a_n)$ on the right. Cancel the finite
$\mu(b)$. Thus the interval is compact and the closed constraints
have the finite intersection property. There is a simultaneous
solution on all of $Y$.

**Decompositions.** If $\mu\circ g=\nu+\rho$, lift $\nu$ and take
the positive difference in the original interval to lift $\rho$.
For a fair split of $p\circ g$ apply this to $2p$ and $a+b$.
Both lifts have mass one. This gives the specified preimages of the
two components with exactly the required parent $p$.

## What holds without open preservation?

The interval identity also holds for **any coframe map**
$H:\mathcal S(Y)\to\mathcal S(X)$ acting by
[transport of finite laws](CONGRUENCE_LAWS.md#maps-carriers-and-faithfulness).
Pass to the full congruence frames. The order dual of $H$ is a frame
homomorphism. Apply interval lifting to the continuous congruence
valuations. The lifted σ-valuation restricts to a sublaw on $X$.
To check its image on $Y$ one need only know its values on images
of closed congruences. These are complemented, so the lifted law
agrees there with the continuous law of its restriction.

In particular midpoint preservation and lifting hold even when
a coframe map moves the observables. Agreement on observable zeros
is the additional information used in the map theorem.

### One faithful law suffices for a known coframe map

Assume just that $X$ has a faithful finite law $\mu$. Let $H$ be
a coframe map as above. Write $K$ for its action on probabilities.
Then

$$
 H\text{ is a σ-locale pullback}
 \quad\Longleftrightarrow\quad
 p\sim_X q\ \Longrightarrow\ Kp\sim_Y Kq .
$$

In fact **the zero class of each individual output determines $H$**.
Here are the two steps.

* Each nonempty complemented region $A$ of $\mathcal S(X)$ is the
  carrier of a probability. Split $\mu$ along $A$ and its complement.
  The carriers of the two parts join to the whole by faithfulness,
  hence are the two regions. Normalize the first part. It follows that
  for complemented $A,B$ we have $A\le B$ iff for every probability
  $p$, zero Boolean price on $B$ implies zero Boolean price on $A$.
  For the reverse implication use a probability carried exactly on
  the complement of $B$ when this complement is nonempty.
* For $y\in Y$ the set $W=\{p:Kp(y)=0\}$ records the zero test for
  $H(O_y)$, a complemented region. It is a face closed under countable
  mixtures. It is saturated under input zero agreement iff it equals
  $Z_x$ for some open $x$. By the preceding order test this is equivalent
  to $H(O_y)=O_x$. Thus zero agreement tests exactly preservation of
  opens.

Coframe maps agreeing on opens agree also on their complements.
All regions are meets of finite joins of opens and their complements,
by the presentation of a congruence by its identifying pairs. This
proves both uniqueness claims without fittedness or a countable basis
on either side. For unrestricted σ-frames there is also a
[map theorem using unbounded valuations](ADDITION_RECONSTRUCTION.md#maps).

## Reading the probabilities on regions

For lattices admitting a fitted presentation with a faithful finite
law, take **any** recognized observable families $S,T$. One can
replace the abstract probability sets by all probabilities on their
respective region lattices, using agreement on zeros in $S,T$.
[Restriction is a bijection](MIXTURE_RECONSTRUCTION.md#the-region-version)
preserving midpoints and the relation. Hence the same three tests
recognize exactly the maps from a unique σ-frame homomorphism
$T\to S$. Every such homomorphism induces exactly one action.

## Checked proofs

* [MixtureMaps](../LocaleLean/Integration/MixtureMaps.lean),
  [ProbabilityModel](../LocaleLean/Integration/ProbabilityModel.lean),
  [ProbabilityMaps](../LocaleLean/Integration/ProbabilityMaps.lean) and
  [ProbabilityEquiv](../LocaleLean/Integration/ProbabilityEquiv.lean)
  contain `Model.map_iff`, `Model.iso_iff` and `map_iff_push`.
* [SaturatedFaces](../LocaleLean/Integration/SaturatedFaces.lean)
  contains `Model.pre_iff_relation`.
* [CompactSublaws](../LocaleLean/Integration/CompactSublaws.lean) and
  [SublawLifting](../LocaleLean/Integration/SublawLifting.lean)
  contain `compact_sublaws`, `realize_sublaw`, `lift_finite`,
  `lift_sublaw` and `lift_decomposition`.
* [CoframeLifting](../LocaleLean/Integration/CoframeLifting.lean) and
  [TransportProbability](../LocaleLean/Integration/TransportProbability.lean)
  contain `transport_sub`, `transport_split`, `lifts_transport` and `Model.action`.
* [DeterministicProbabilities](../LocaleLean/Integration/DeterministicProbabilities.lean)
  contains `Model.deterministic_iff`, `ProbabilityLaw.deterministic_iff`
  and `constant_noise`.

* [ComplementedZeros](../LocaleLean/Integration/ComplementedZeros.lean),
  [CoframeZeros](../LocaleLean/Integration/CoframeZeros.lean) and
  [CoframeMaps](../LocaleLean/SigmaSublocale/CoframeMaps.lean) contain
  `complemented_le`, `determines_coframe`, `locale_iff_respects`,
  `coframe_ext` and `pullback_iff_opens`.
