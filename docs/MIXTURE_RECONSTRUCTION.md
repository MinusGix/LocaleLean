# Recovering the logic and its prices from fair mixtures

Start with a set $D$, one binary operation $m$ and an equivalence
relation $\sim$. The intended interpretation is

* $D$ is the set of all probability σ-valuations on a σ-frame $X$,
* $m(p,q)$ is the equal mixture of $p$ and $q$,
* $p\sim q$ means that the same **observable opens** have price zero.

Forget the names of the opens, every numerical price, and the entire
region lattice. Keep just $(D,m,\sim)$.

**Reconstruction theorem.** If $X$ admits a faithful finite law, these
data recover $X$ up to order isomorphism, hence as a σ-frame, and every
evaluation $p(x)$. The faithful law is not part of the input. No
basis, fittedness, topology on $D$ or point representation is assumed.
If a member of $D$ is marked, its own numerical law is recovered.
There is also an [exact test for maps](PROBABILITY_MAPS.md).

For **every presentation of the random coin lattice**, one can use all
probabilities on the region lattice as $D$ and form $\sim$ by comparing
zeros on the chosen observable family. This gives the same data up to
isomorphism. If the laws are still labeled by their evaluations on
regions, [the partition alone](NULL_AGREEMENT.md#using-only-probabilities)
recovers the actual embedded family.

## The formula

Form subsets of $D$ by

$$
 C_p=\{q:p\sim m(p,q)\},\qquad
 \mathcal Z=\{\varnothing\}\cup\{C_p:p\in D\}.
$$

Use **reverse inclusion** on $\mathcal Z$. The isomorphism sends
$x$ to $Z_x=\{p:p(x)=0\}$. Thus the logic can be recovered before any
of the prices have been reconstructed.

**Small example, by hand.** For the three-element chain $0<x<1$ the
probabilities are $p_t$ with $p_t(x)=t$ for $0\le t\le1$. The partition
has two classes, $\{p_0\}$ and all the rest. The sets in $\mathcal Z$
are $D,\{p_0\},\varnothing$. Giving the two points the discrete logic
leaves the probability interval and its midpoint operation unchanged.
With the complementary observation now available, $p_1$ becomes
a separate class, $\{p_1\}$ joins $\mathcal Z$ and the four-element
Boolean algebra is recovered. The hidden partition makes the difference.

### Exact hypotheses for the formula

The elementary fact about mixing is

$$
 p\sim m(p,q)\quad\Longleftrightarrow\quad
 \forall x,\quad p(x)=0\Longrightarrow q(x)=0.
$$

Under this rule, antitonicity of $x\mapsto Z_x$ and $Z_1=\varnothing$,
the formula works **iff** the following hold.

1. Each $p$ has a greatest zero $z_p$. Thus $p(x)=0$ iff $x\le z_p$.
2. Every $x\ne1$ occurs as $z_p$ for some $p$.

Indeed $C_p=Z_{z_p}$. Conversely, if the formula is an isomorphism,
write $C_p=Z_x$. Membership $p\in C_p$ and the mixing rule show that
$p(y)=0$ iff $C_p\subseteq Z_y$, which is equivalent to $y\le x$.
Every proper test must give a nonempty set in $\mathcal Z$.

For a faithful finite $\mu$, the zero σ-ideal of every $p$ is
principal. Choose countably many of its members with $\mu$-prices
approaching the supremum. Their join is still zero under $p$ and
maximality of its $\mu$-price makes it greatest by faithfulness.
To realize a proper $x$, normalize the law

$$
 y\longmapsto\mu(x\vee y)-\mu(x).
$$

Its total is positive. Its zeros are exactly the elements below $x$.
Only this existence proof uses the reference. An empty probability
set poses no problem for the one-element logic.

## How to read a numerical price

Take $Z\in\mathcal Z$. Among **all** functions $f:D\to[0,1]$ satisfying

$$
 f(m(p,q))=\tfrac12(f(p)+f(q)),\qquad f|_Z=0
$$

there is a greatest one in pointwise order. For $Z=Z_x$ it is precisely
$p\mapsto p(x)$. The formula does not assume continuity or the ability
to take arbitrary real convex mixtures.

Here is a second formula with a quantitative error bound. A certificate
of depth zero gives bound 1 on any law or bound 0 on a member of $Z$.
For depth $n+1$, write $p=m(q,r)$, take a depth-zero bound on $q$
and a depth-$n$ bound on $r$, and average. Only one branch continues.

* Every such bound $t$ dominates every eligible score $f(p)$.
* At each depth $n$ there is a certificate with
  $p(x)\le t<p(x)+2^{-n}$, including at prices zero and one.

Consequently $p(x)$ is the infimum of the certificates. Since the
depth-$n$ bounds are multiples of $2^{-n}$, the smallest is exactly
upward dyadic rounding. This last arithmetic observation is a paper
deduction. The strict error estimate is checked in Lean. This is
a representation by finite witnesses, with no assertion that searching
an abstract probability set is effective.

**Proof of the estimate.** Every $p$ splits into two positive sublaws
at $x$, one carried by $x$ and one vanishing there. They have masses
$p(x)$ and $1-p(x)$. Normalize a part $s$ with mass $t\ge1/2$ to
obtain $q=s/t$. The residual $r=2p-q$ is a probability since the
coefficient of $s$ is $2-1/t\ge0$. Now $p=m(q,r)$ and $q(x)$ is
zero or one. Use its exact depth-zero bound and repeat on $r$.
At depth zero the strict bound follows by treating zero separately.
This proves the estimate by induction and forces the greatest-score
formula. The same argument works for any complemented test on
a coframe of regions.

### Certainty

A component of $p$ is any law reached by following one branch through
a finite sequence of fair splittings, allowing zero steps. Then

$$
 p(x)=1\quad\Longleftrightarrow\quad
 \text{no component of }p\text{ belongs to }Z_x .
$$

A zero component forces the price below one by averaging. Conversely
a price below one has a finite certificate with bound below one, hence
a zero component. A bounded midpoint-affine score vanishing on $Z_x$
and equal to one on all these certain laws must equal the evaluation
everywhere. Repeatedly use a split with a decisive first part. After
$n$ steps any disagreement is at most $2^{-n}$.

## The face characterization

The partition and the midpoint operation give a second description of
the very same family $\mathcal Z$. A subset $W\subseteq D$ occurs iff

1. $W$ is a union of equivalence classes,
2. $m(p,q)\in W$ iff $p,q\in W$,
3. if $r_i=m(p_i,r_{i+1})$ for all $i$ and every $p_i\in W$, then $r_0\in W$.

Condition 2 is the face condition with closure under midpoints.
Condition 3 is closure under countable mixtures with geometric weights.
The sequence $r_i$ exists and is unique for any $p_i$, since the law
$\sum_{j\ge0}2^{-j-1}p_{i+j}$ solves the recursion and any two solutions
differ by at most $2^{-n}$ on each evaluation after $n$ steps. Thus every
map preserving midpoints preserves these countable mixtures.

For sufficiency take a nonempty $W$. Choose $p_i\in W$ for which
$\mu(z_{p_i})$ approaches its infimum over $W$. Their geometric mixture
$p$ lies in $W$ and has $z_p\le z_{p_i}$ for every $i$. Its greatest
zero therefore achieves the minimum price. For $q\in W$, the greatest
zero of $m(p,q)$ is below $z_p$. Minimality and faithfulness force
equality. Thus $p$ has precisely the common zeros of $W$ and $W\subseteq C_p$.
Conversely if $q\in C_p$, saturation puts $m(p,q)$ in $W$ and the face
condition puts $q$ there. This proves equality. The argument giving
a law with exactly the common zeros only needs closure under mixtures.

## The region version

Let $L=\mathcal S(X)$ for some fitted $X$ with faithful finite law.
Choose any observable family $S$ recognized by the [presentation
test](ALL_LOGICS.md). Restriction from probabilities on $L$ to those
on $S$ is a bijection. Surjectivity follows from
[universal extension](CONGRUENCE_LAWS.md#which-entire-lattices-admit-extensions).
The original finite reference has a faithful restriction to $S$ and
itself gives an extension, so all finite extensions are unique.
Restriction commutes with mixtures and takes zero agreement on $S$
to the corresponding relation for the abstract σ-frame $S$.

These facts explain exactly what crosses the gap between the two
reconstructions. The [null order](NULL_RECONSTRUCTION.md) gives $L$
and its probability set. An observable zero partition selects $S$.
Once the names of the regions have been erased, $(D,m,\sim)$ still
gives the abstract logic, every price on it and all its maps. One
can then form the σ-sublocale lattice anew.

## Lean references

* [MixtureOrder](../LocaleLean/Integration/MixtureOrder.lean) and
  [ProbabilityLogic](../LocaleLean/Integration/ProbabilityLogic.lean)
  give `represents_iff`, `Represents.iso`, `reconstruction` and `region_reconstruction`.
* [ProbabilityHalves](../LocaleLean/Integration/ProbabilityHalves.lean),
  [DyadicPrices](../LocaleLean/Integration/DyadicPrices.lean) and
  [MixtureFaces](../LocaleLean/Integration/MixtureFaces.lean) give
  `decisive_open`, `decisive_complemented`, `Decisive.approx`, `price`,
  `maximal`, `certain` and `identify`.
* [CountableFaces](../LocaleLean/Integration/CountableFaces.lean) and
  [SaturatedFaces](../LocaleLean/Integration/SaturatedFaces.lean) give
  `series_unique`, `map_series`, `Model.common` and `Model.family_iff_face`.
* [ProbabilityModel](../LocaleLean/Integration/ProbabilityModel.lean) and
  [TransportProbability](../LocaleLean/Integration/TransportProbability.lean)
  give `region_model`, `full_region`, `Model.equiv` and `Model.read_iso`.
