# Recovering the observable opens with two prices

Let $P$ be the order of null pieces of the random fair-coin locale and
$J=\mathcal B(P)$ its [bounded-join completion](NULL_RECONSTRUCTION.md).
The recognition problem asks for the actual family of observable opens
inside $J$. There are [continuum many candidates](OBSERVABLE_RECOGNITION.md).

**One price function always leaves continuum many possibilities.
Two suitably chosen price functions recover the original family by an
explicit formula.** The lower bound holds even for infinite valuations.
For the upper bound, start with any faithful probability law. The second
law can be faithful, normalized and as close as desired to the first.

Here a price function gives outer prices of regions. The reconstruction
formula reads only the prices of **complemented elements of $J$**.
All finite laws give zero on the principal ideals, which correspond to
the original null pieces. Attaching a list of those zeros to $P$ gives
no extra information.

## The formula in the abstract lattice

Let $p,q:J\to[0,\infty]$ be the two price functions. For a complemented
element $C$ and positive finite $t$, put $t\in S(C)$ if for every
$a<t<b$ with $0\le a$ there is a nonzero complemented $A\le C$ such
that

$$
    a p(B)\le q(B)\le b p(B)
    \qquad\text{for every complemented }B\le A.
$$

The quantifier over all $B$ matters. An average over a single region
can mix distant values.

1. Take all complemented $C$ with $S(C)\cap S(C^c)=\varnothing$.
2. Take the joins in $J$ of sequences of these elements.

The result is exactly the original family of opens under the hypothesis
below. The definitions are `Order.Likelihood.spectrum`, `Split` and
`Observable` in [LikelihoodTests.lean](../LocaleLean/Integration/LikelihoodTests.lean).
They work on any complete lattice and commute with order isomorphisms
matching prices on complemented elements.

**Hypothesis on the supplied pair.** Use the usual stream presentation
$\Omega=2^{\mathbb N}$ of the random coin locale. Let $p,q$ come from
finite valuations $\nu,\eta$, with $\nu$ faithful. Write $\rho,\tau$
for the corresponding [ordinary measures](STREAM_SYMMETRIES.md#finite-laws).
Assume $\tau=w\rho$ for a continuous, strictly positive, finite
**injective** function $w$ on $\Omega$. Neither $w$ nor any particular
stream, cylinder or observable occurs in the formula. In particular one
need not supply the labels of the coordinates to the reconstruction.

This hypothesis specifies how the two laws relate to the intended
observations. If one merely asks that the laws be faithful probabilities,
any competing presentation can carry the transported pair. Arbitrary
tuples of unlabeled compatible valuations do not select the original
presentation. For example, taking the same price twice retains the
full ambiguity of a single price.

## Why it works

Write $O(U)$ for the region induced by an ordinary open $U$ after
passing to the random quotient. Define the closed support

$$
  K_Z=\{x\in\Omega:\ Z\wedge O(U)\ne 0
        \text{ for every open neighborhood }U\text{ of }x\}.
$$

These streams are ordinary witnesses external to the pointless locale.
Every nonempty region has nonempty support. Indeed the union of all
ordinary opens whose induced regions miss $Z$ still misses $Z$. One
can use a countable subunion and the local open join law. In Lean the
argument takes the greatest representative of the zero class of $Z$,
then the greatest ordinary representative of that random open.

If $C,D$ are complementary, $K_C\cup K_D=\Omega$ by full support of
the fair measure on ordinary opens. If the two closed supports are
disjoint, their complements form an ordinary clopen partition, and
$C=O(K_C)$ and $D=O(K_D)$. Conversely an ordinary clopen partition
has disjoint supports. See
[StreamSupport.lean](../LocaleLean/Integration/StreamSupport.lean),
`ordinary_clopen_iff`. The distinction between ordinary clopens and
clopens of the random quotient is essential.

### Spectra

Even without injectivity of $w$, for each complemented $C$ we have

$$
                         S(C)=w[K_C].
$$

For the inclusion from right to left take $x\in K_C$. On a sufficiently
small open neighborhood $U$ of $x$ the ratio lies between $a$ and $b$.
Then $C\wedge O(U)$ is nonzero and complemented. On each complemented
subregion $B$ both prices are ordinary measures of the same representative,
which can be intersected with $U$. Integrating the pointwise bounds gives
the required inequalities.

Conversely, if $A$ enforces a band $[a,b]$, every $x\in K_A$ satisfies
$w(x)\in[a,b]$. Otherwise restrict $A$ to a neighborhood of $x$ on
which the ratio lies strictly beyond that band with a positive gap.
The resulting nonzero complemented region has strictly positive base
price by faithfulness, a contradiction. Thus each neighborhood of
$t\in S(C)$ meets the compact image $w[K_C]$, by first choosing a
slightly narrower band. This proves equality. See
[LikelihoodSpectrum.lean](../LocaleLean/Integration/LikelihoodSpectrum.lean),
`ContinuousRatio.spectrum_eq`.

Injectivity of $w$ now turns disjointness of spectra into disjointness of
supports. The first stage of the formula recovers exactly the ordinary
clopens. The second works since ordinary opens are countable unions of
clopens, random opens are their quotient, and open sublocales preserve
countable joins. The Lean statements `SeparatingRatio.observable_iff`
and `SeparatingRatio.recovered` in
[PriceReconstruction.lean](../LocaleLean/Integration/PriceReconstruction.lean)
give the result both on regions and on $J$.

### Recovering the support of a null piece

For **any** region $Z$, including one with no nonempty $G_\delta$ part,
take instead

$$
             V(Z)=\bigcap_{C\ge Z,\ C\ \mathrm{complemented}} S(C).
$$

Then $V(Z)=w[K_Z]$. Every such $C$ has $K_Z\subseteq K_C$. For equality
one can take the closed complement of $O(\Omega\setminus K_Z)$, which
contains $Z$ and has exactly its support. Thus a nonempty null piece
has a nonempty set of values even though both of its prices vanish.
With an injective $w$, density is equivalent to $V(Z)=V(1)$.
These are `ContinuousRatio.values_eq` and `SeparatingRatio.dense_iff`.
They recover supports, which can coincide for distinct regions.

## Constructing a second law

Take the continuous injection $t:\Omega\to[0,1]$ given by ternary
digits $0,2$. For any $0<\varepsilon<\infty$ put

$$
 w(x)=\frac{1+\varepsilon t(x)}
            {\int (1+\varepsilon t)\,d\rho},\qquad \tau=w\rho .
$$

For any faithful probability base $\nu$, the resulting $\eta$ is again
a faithful probability. For every region $Z$,

$$
 p(Z)\le(1+\varepsilon)q(Z),\qquad
 q(Z)\le(1+\varepsilon)p(Z).
$$

The bounds first hold on ordinary measures, hence on random opens.
Take infima over open neighborhoods to obtain the inequalities on all
regions. See [StreamTilt.lean](../LocaleLean/Integration/StreamTilt.lean),
`exists_separating_ratio`.

There is also a symmetry result independent of the reconstruction
formula. A symmetry preserving the base law preserves a dominated
second law exactly when its ordinary stream representative fixes the
Radon–Nikodym derivative almost surely. An injective derivative forces
the identity on **all** regions. Measurability and injectivity suffice
for this implication. Continuity was used in the direct recovery
formula. See [PriceChange.lean](../LocaleLean/Integration/PriceChange.lean),
`Keeps.ratio_iff` and `rigid_pair`.

## Why one price never suffices

[OnePrice.lean](../LocaleLean/Integration/OnePrice.lean), `one_price`,
proves the following uniform lower bound. Let $\nu$ be **any**
σ-valuation on the random coin opens, and fix finitely many arbitrary
regions. Among the symmetries fixing each of those regions and preserving
$\nu^*$ everywhere, there are continuum many distinct images of the
observable family.

* For a faithful finite law, normalize and use the
  [measured classification](COIN_LOGIC.md) to change coordinates.
  The fair-coin switch construction can fix all the regions below any
  one proper region as well as the finite marks. Conjugation transports
  the price identity, the marks and the distinct families.
* If every nonempty open costs infinity, the price simply distinguishes
  bottom from everything else. Otherwise choose a nonzero clopen $c$
  of finite price. Write $A$ for the region of its complement and let
  $\lambda(v)=\nu(c\wedge v)$. If $\operatorname{Ran}(\lambda)\vee A$
  is proper, fix everything below that join. This preserves
  $\lambda^*$ since intersection with its random core preserves price.
* If the join is top, add to $\lambda$ the fair law restricted to the
  complement of $c$. The sum is finite and faithful, since its random
  core contains both $\operatorname{Ran}(\lambda)$ and $A$. Apply the
  faithful case fixing everything below $A$.

In the last two cases the protected law agrees with $\nu$ on opens
below $c$, hence on every region below $O_c$ by intersecting open
neighborhoods with $c$. The symmetry also fixes every part of $A$.
Modularity across the complementary split therefore preserves $\nu^*$
on all regions, including those of infinite price. The upper bound
on the number of families already holds without marks or prices.

## Scope

All displayed recovery and obstruction results above have Lean proofs.
The ordinary representation, the stabilizer criterion and the
topological recovery test play different roles. Rigidity alone would
give no explicit procedure for recognizing an open. The spectrum
calculation gives that procedure under the stated hypothesis.
No priority claim is intended.
