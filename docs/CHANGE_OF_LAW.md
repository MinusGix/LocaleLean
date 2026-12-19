# When does a change of law have a price?

Let $\mu$ and $\nu$ be finite σ-valuations on the same fitted σ-frame.
How can we tell whether there is one integrable ticket, priced under
$\mu$, whose value on each report $U$ equals $\nu(U)$?

## The criterion

**Proved.** The following are equivalent.

1. There is a unique signed $L^1(\mu)$ class $x$ with
   $\int_U x\,d\mu=\nu(U)$ for every old open $U$.
2. $\operatorname{Ran}(\nu)\le\operatorname{Ran}(\mu)$.
3. Every open of full $\mu$-mass has full $\nu$-mass.
4. Every $\mu$-null **sublocale** is $\nu$-null.
5. For every $\varepsilon>0$ there is $\delta>0$ such that for every
   sublocale $Z$, $\mu^*(Z)<\delta$ implies $\nu^*(Z)<\varepsilon$.

If a filtration of finite observations generates the opens, these are
also equivalent to uniform integrability of the finite likelihood ratios
$\nu(C)/\mu(C)$. The choice of generating filtration makes no difference.
The first five tests work even when no such filtration has been given.

[The signed theorem](../LocaleLean/Integration/RadonNikodym.lean)
proves the first equivalence and the filtration comparison.
[Closed witnesses](../LocaleLean/Integration/NullStructure.lean)
give the next two equivalences, and
[Borel–Cantelli](../LocaleLean/Integration/BorelCantelli.lean) supplies
the uniform bound. Its converse follows by taking arbitrarily small
$\varepsilon$ on a null region.

### Why test sublocales?

Ordinary fair-coin probability on the original space of streams gives
every nonempty open positive probability. Testing just null opens would
admit a point mass on the all-tails stream. The open “some head occurs”
has full fair-coin mass and zero mass under that point law. Condition 3
immediately rules out its density. The closed complement witnesses the
failure of condition 4.

Once the reference law is faithful the situation changes. Its random
sublocale is the whole space, so **every finite law on these opens admits
a signed density**. In particular, recording all the open reports of the
random coin locale already restricts which priors can be formulated there.
A prior singular to the reference law on the original streams cannot
simply be transported to this quotient.

There is also a useful test in the other direction. Two laws give the
same random sublocale iff they agree on which sublocales are null. They
can give different prices to the same report. Thus the order of random
sublocales describes which changes of law admit densities.

## How the proof works

### 1. Pass from zero to small

Suppose the implication about nullity holds, yet there are regions of
arbitrarily small $\mu$-mass with $\nu$-mass at least $\varepsilon$.
Cover them by opens $U_n$ with $\mu(U_n)<2^{-n}$. Their persistent
occurrence has $\mu$-mass zero by the first Borel–Cantelli lemma.
Every tail union still has $\nu$-mass at least $\varepsilon$. Continuity
from above on sublocales gives the same lower bound on the persistent
region. This contradicts the implication.

### 2. Price arbitrary regions

Each sublocale $T$ has a [signed indicator](../LocaleLean/Integration/SubEvent.lean)
$e_T$ with

$$
\int_V e_T\,d\mu=\mu^*(T\wedge\operatorname{open}(V)),
\qquad \|e_T\|_1=\mu^*(T).
$$

Take decreasing open supersets whose masses tend to $\mu^*(T)$. Their
tickets are Cauchy. The main estimate is that for $B\le A$,
$\|\mathbf 1_A-\mathbf 1_B\|_1\le\mu(A)-\mu(B)$. Cover the difference
by an open $W$ of arbitrarily small excess mass. Intersect both tickets
with $W$. This preserves their difference, and the negative account
now costs at most the excess. Completeness and continuity of the
integral on each open finish the construction.

This also provides a way to bound the norm of a finite signed sum of
open indicators. Split along an open and its closed complement at each
step. Collect the pieces on which the coefficient is positive into a
complemented sublocale $P$. If $s(T)$ denotes the sum's value on $T$,
then its norm is at most $2s(P)-s(\top)$.
[This sign test](../LocaleLean/Integration/VariationTests.lean)
works even when the old opens have no open complements.

### 3. Buy at neighboring prices

For $q\ge0$ write $G_q(T)=\nu^*(T)-q\mu^*(T)$. Choose an old open $U_q$
whose gain is within $\eta$ of the best gain over **all** sublocales.
This is possible since covering any proposed purchase by an open can
only increase its $\nu$-value and can add arbitrarily little $\mu$-cost.

Now fix a complemented region $T$. If some purchase inside $T$ improved
the gain by more than $\eta$ over $T\wedge U_q$, use it there and keep
the old purchase outside. That beats the global bound. The same choice
of $U_q$ therefore works inside every such $T$.

Choose a mesh $d>0$, put $q_i=id$, and abbreviate
$a_i=G_{q_i}(T\wedge U_{q_i})$ and $b_i=\mu^*(T\wedge U_{q_i})$.
Testing each purchase at the neighboring price gives

$$
d b_{i+1}-\eta\ \le\ a_i-a_{i+1}\ \le\ d b_i+\eta.
$$

Sum these inequalities. The endpoint at zero is within $\eta$ of
$\nu^*(T)$. At a sufficiently high price, buying nothing is nearly
optimal uniformly in $T$ by step 1. The gap between the two sums costs
at most $d\mu(\top)+2n\eta$. Choose a fine mesh, a high enough last
price, then a small enough $\eta$. The resulting
[finite sum of open tickets](../LocaleLean/Integration/DensityApproximation.lean)
approximates $\nu^*$ uniformly on complemented sublocales. No nested
choice of the optimizing opens is required.

### 4. Take the limit

Apply the sign test to differences of these approximations. Uniform
accuracy on complemented sublocales makes the sequence Cauchy in
$L^1$. The limit has the required integrals on opens, which determine
the class uniquely. Conversely every signed class factors through the
random quotient in its open integrals, so a full open has the same
integral as the whole space. This proves necessity.

## Which kind of density?

A signed class is represented by two integrable lower accounts with
subtraction performed after integration. It is possible for all its
prices on regions to be nonnegative while every presentation needs
losses. The [closed restriction theorem](../LocaleLean/Integration/ClosedDensity.lean)
says that for a faithful law, restricting to the complement of an open
has a single nonnegative lower density exactly when the open has an
open complement. Apply it to [silence after the alarm](SIGNED_GAMES.md).

The distinction also explains the relation with
[Goubault-Larrecq, Theorem 27](https://arxiv.org/pdf/2307.01788#page=22),
which studies density functions on ω-topological spaces and includes a
Hahn decomposition condition. Our target is a signed class on a fitted
σ-frame with both laws finite. The question of coherent nested *open*
positive regions for lower densities remains separate.

See also [probability zero](PROBABILITY_ZERO.md),
[almost sure laws](ALMOST_SURE_LAWS.md) and
[what the martingale observer actually sees](MARTINGALES.md).
