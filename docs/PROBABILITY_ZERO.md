# The internal structure of probability zero

A game pays one coin on average. However detailed a nonempty report we
obtain, it still allows arbitrarily large conditional averages. Is there
anything left where the average exceeds **every** finite bound?

On the random coin locale the answer is yes. There is a dense, nonempty
sublocale there. It has probability zero. Even more surprisingly, **every
sublocale of the random coin space is the join of its null parts**.
For any chosen null part, a single extra real-valued observation can make
its inverse image empty while preserving all original report prices.

This note asks what distinguishes such exceptions. The companion
[almost sure laws](ALMOST_SURE_LAWS.md) asks which probabilistic conclusions
become exact, and [research directions](RESEARCH_DIRECTIONS.md) lists
further experiments. “Proved” below means checked in Lean in this project.
The philosophical readings are proposals.

## Three senses of impossible

An **open** is an available positive test. Its success may be witnessed
by a report. The **closed sublocale** complementary to the open describes
failure, even when failure itself has no open certificate. Arbitrary
sublocales let us impose entire families of conditions, such as passing
each of infinitely many tests. The smallest sublocale $\bot$ is empty.
A nonempty sublocale need have no points.

For a valuation $\mu$ the outer mass of a sublocale $Z$ is

$$
\mu^*(Z)=\inf\{\mu(U)\mid Z\leqslant\operatorname{open}(U)\}.
$$

It answers how cheaply one can cover $Z$ by **one report**. In particular,
each of the following is a different question.

| Question | Test |
|---|---|
| Is the description already inconsistent here? | $Z=\bot$ |
| Can I insure against it for arbitrarily little? | $\mu^*(Z)=0$ |
| Does a particular change of observations rule it out? | $b^*Z=\bot$, where $b$ maps old opens to new opens |

For the fitted, finite, mass-preserving refinements used below,
[outer mass is preserved](../LocaleLean/Integration/ConditioningHull.lean).
So the first and third tests imply the second. Whether the second implies
the third depends on **which** observations we add. Even a faithful
valuation, one for which a strict inclusion of opens costs positive
mass, can have nonempty null sublocales. Faithfulness rules out nonempty
null *opens*.

There is a [test on the order of exact exceptions](SURVIVAL.md)
for which of them can survive a single change of observations.
The pattern determines every comparison between the new images of
old null parts. On the coin, [continuum many changes](DISAPPEARANCE_TESTS.md)
are necessary and sufficient to distinguish all null parts.

The ordinary Boolean measure algebra answers questions modulo null
differences. It assigns zero to every null event. Here we can study the
order, intersections, density and inverse images of the exceptions *before*
identifying them. This distinction is central to the random locale in
[Simpson's account of measure and sublocales](https://pages.jh.edu/rrynasi1/FoundationsOFMath/Literature/Frames%2BLocales/Simpson2012MeasureRandomness%2BSublocales.pdf#page=17).

## Can a null region support a probability law of its own?

On the ordinary coin space, yes. The all-tails stream has fair-coin
probability zero and supports a perfectly good point mass. Passing to
the random locale changes this answer.

**Proved.** Suppose the space is fitted and $\mu$ is finite and faithful.
The following conditions on a sublocale $Z$ are equivalent.

1. $\mu^*(Z)=0$.
2. $Z$ contains no nonempty closed sublocale of the ambient space.
3. Every finite σ-valuation on the opens of $Z$ has total mass zero.
4. There is no probability σ-valuation on the opens of $Z$.

Conditions 2–4 mention no reference law. In particular, changing one
faithful finite law to another on this fixed space leaves *all* the
null regions unchanged. Even an arbitrary finite law here, which may
lack faithfulness, must give them zero.

Here is the main step. For **any** finite law on a fitted space and any
$\varepsilon>0$ there is an old open $U$ such that

$$
F=\operatorname{Ran}(\mu)\wedge\operatorname{closed}(U)\le Z,
\qquad \mu^*(Z)<\mu^*(F)+\varepsilon .
$$

So every positive region has a positive closed witness *relative to
the random sublocale*. The proof uses Boolean complements in the
[conditioning construction](../LocaleLean/Integration/ConditioningNormalForm.lean)
to approximate the event of $Z$. To check actual containment, take any
old open $V$ containing $Z$. The approximation gives $V\vee U$ full mass,
so it covers the random sublocale. Thus $F\le\operatorname{open}(V)$.
Fittedness lets us conclude $F\le Z$ by doing this for every such $V$.
Faithfulness makes the random sublocale the whole space.

When $Z$ has positive mass, the normalized restriction is a probability
law on its own opens. On the open inherited from $V$ it gives

$$
\frac{\mu^*(Z\wedge\operatorname{open}(V))}{\mu^*(Z)} .
$$

Conversely, push any finite law on $Z$ to the ambient space. Its outer
mass on $Z$ equals its entire mass. The comparison theorem below forces
that to be zero when $\mu$ is faithful and $Z$ is null. See
[closed witnesses](../LocaleLean/Integration/NullStructure.lean) and
[the intrinsic characterization](../LocaleLean/Integration/IntrinsicNull.lean).

**Why faithfulness matters.** The [product of two random coin locales](JOINT_RANDOMNESS.md#a-probability-zero-region-with-a-probability-law-of-its-own)
has no points. The independent law gives positive mass to every nonempty
open. Nevertheless its diagonal has mass zero and carries a whole copy
of the random fair-coin law. The open saying the streams disagree has
full mass and is strictly smaller than top. Taking the joint random
quotient eliminates the diagonal.

### What changes when we change the prior?

**Proved.** For finite laws on the same fitted space,

$$
\begin{aligned}
\operatorname{Ran}(\nu)\le\operatorname{Ran}(\mu)
&\iff \text{every open of full }\mu\text{-mass has full }\nu\text{-mass}\\
&\iff \forall Z,\ \mu^*(Z)=0\ \Longrightarrow\ \nu^*(Z)=0 .
\end{aligned}
$$

These are also exactly the conditions for a
[signed Radon–Nikodým derivative](CHANGE_OF_LAW.md), without any
hypothesis about a generating sequence of observations.

One direction tests closed complements. For the other, the random
sublocale of $\mu+\nu$ is the join of the two random sublocales. Under
the inclusion it equals $\operatorname{Ran}(\mu)$. A positive witness
for $\mu+\nu$ inside a $\mu$-null region would give a relatively closed
piece whose open complement has full $\mu$-mass, hence full mass for both
laws. This contradicts its positive mass.

This also clarifies a choice in conditioning on null events. We can
place a new law on the all-tails singleton of the original space. There
is **no** analogous operation of placing a normalized σ-valuation on a
nonempty null part of the faithful random locale. A proposed posterior
there needs an explanation of what changed. Did we move to an earlier
space, take a limit of neighborhoods, specify a sampling experiment or
weaken countable additivity? Each proposal has different data. The theorem
alone does not prescribe a rule of belief.

The [conditioning experiments](CONDITIONING_AT_ZERO.md) make two of
these choices precise. Decreasing positive reports with the same limit
and the same generated filter give opposite limiting bets. On the null
part itself every finitely additive pricing of clopens admits arbitrarily
cheap countable partitions of certainty, assuming clopens generate.
Yet every preselected countable list of covers can be passed.

There is an even sharper separation. A dense null region on the
random fair-coin locale supports **no** probability law, yet all
ambient laws can be [imitated on fixed clopens](LIMITING_PRICES.md)
by approaching it through positive reports. Even if every finite price
is kept fair, an arbitrarily cheap open bet has large price swings.
With a [preselected countable list](COUNTABLE_TESTS.md) of clopens one
can even imitate prices that value a whole partition of certainty at zero.

### What two incompatible priors can have in common

**Proved.** The intrinsic characterization also holds for a finite law
on a fitted base whenever $Z\le\operatorname{Ran}(\mu)$. The whole base
can lack faithfulness. Thus two laws agree about nullity on every
sublocale of their intersection of random sublocales. See
[CommonRandom](../LocaleLean/Integration/CommonRandom.lean).

For distinct interior coin biases, each law gives the other's random
sublocale mass zero. Their common part is dense. Even intersecting
**all** interior biases leaves a region strictly larger than the
smallest dense sublocale. It contains disjoint nonempty pieces on which
the last rare block starts at a specified time. All these pieces cost
zero for every coin bias. [The frequency example](COIN_FREQUENCIES.md)
gives the construction and the precise sense in which all the biases
can still be approached.

## Every region is determined by its null parts

**Proved for the random fair-coin locale.** Given sublocales $A,B$,

$$
A\le B
\quad\Longleftrightarrow\quad
\text{every null }N\le A\text{ satisfies }N\le B .
$$

Equivalently, in the lattice of sublocales,

$$
A=\bigvee\{N\mid N\le A,\ \mu^*(N)=0\}.
$$

This includes $A=\top$. **All the null sublocales together have join of
mass one. Any countable family has join of mass zero.** There can be no
largest null sublocale, even though there is a smallest full one.
Countable additivity is intact. An arbitrary join is a different operation
from a countable sum.

Here is how to find a witness to $A\nleq B$.

1. Fittedness gives an open $U$ containing $B$ which fails to contain
   $A$. The part $T=A\wedge\operatorname{closed}(U)$ is nonempty.
2. Inside $T$ take its smallest dense sublocale. It still meets every
   nonempty relative open of $T$. In particular it is nonempty.
3. The relative opens of $T$ have a countable basis given by restrictions
   of finite words. For each nonempty basic report choose an old cylinder
   of arbitrarily small fair-coin cost that meets it. Give the cylinders
   summable budgets. Their union is dense in $T$, so it contains the
   smallest dense sublocale of $T$.
4. The total budget can be arbitrarily small. This gives the required
   null witness in $T$, disjoint from $B$.

This works even when $T$ itself carries no law. The budget is charged
on the ambient coin space. Two positive regions with identical probability
may have different null parts, and those parts suffice to detect every
failure of inclusion. The theorem uses the *incidence* of the null pieces.
A list of their probabilities alone says nothing of the kind. See
[the proof](../LocaleLean/Integration/NullPieces.lean).

**The abstract order suffices.** [Reconstruction](NULL_RECONSTRUCTION.md)
identifies the lattice with the lower families of null pieces closed
under every join that exists in the null order, including the empty
join. All symmetries of the pieces extend uniquely. Even a symmetry
preserving every outer mass can change which sublocales are open.

In fact the [exactly isolable exceptions](EXACT_RECONSTRUCTION.md)
alone suffice, as do the [pieces with no nonempty exact subpart](NO_EXACT_PARTS.md).
The [action of one specified shift](SHIFT_RECONSTRUCTION.md) on
the first order recovers the observable opens and the fair law.
There are also two reconstructions using a restricted class of nulls.
The [dense exact exceptions](DENSE_RECONSTRUCTION.md) recover every
region and identify the smallest dense one. The
[Boolean sublocales](BOOLEAN_RECONSTRUCTION.md) recover the original
observable logic from the single relation that a pair has a Boolean
join. Every vertex has zero price and contains no nonempty exact
exception. The [interval version](RELATIVE_NULLS.md) replaces zero
price by no increase over a fixed starting region.

See [the reconstruction guide](RECONSTRUCTION_GUIDE.md) for what
happens with atoms, other prices and larger bases.

The [signed ticket theorem](CHANGE_OF_LAW.md) makes the loss of
information precise. Every sublocale has a ticket giving its restricted
mass on each open. Its norm equals its outer mass. All the null pieces
above have exactly the same ticket, zero. So even the whole signed
price space forgets distinctions that the sublocale order detects.

## A closed cover that misses a dense region

**Proved.** In the [rare-block game](../LocaleLean/Integration/UnboundedSections.lean)
Ben's first head on toss $m\geq1$ selects $2m$ of Ada's tosses starting
at toss $m$. All tails in that block pays $4^m$. Average over Ben to get
a nonnegative lower payoff $f$ on Ada's random locale. Its integral is one.
For each $n$, the report $f>n$ meets every nonempty open.

Put $O_n=\operatorname{open}(f>n)$, let $F_n$ be its closed complement,
and set $D=\bigwedge_n O_n$. Lean proves

$$
\bigvee_n F_n=\top,\qquad D\ne\bot,\qquad
\mu^*(D)=0,\qquad D\wedge F_n=\bot\quad\text{for every }n.
$$

Each $O_n$ contains the smallest dense sublocale, so $D$ is even dense.
The tail estimate makes its mass zero. The first equality means that
two opens agreeing on every bounded patch agree everywhere. Yet those
patches all miss $D$. In particular

$$
D\wedge\left(\bigvee_n F_n\right)=D
\quad\text{and}\quad
\bigvee_n(D\wedge F_n)=\bot .
$$

There is no corresponding example with sets and ordinary union. The
join here is taken in the lattice of sublocales. For a countable **open**
cover distribution does hold. This is why obtaining open patches is a
substantive improvement in a convergence theorem. See
[the two calculations](../LocaleLean/Integration/NullCantor.lean).

## A price characterization of zero

**Proved for any σ-valuation.** A sublocale $Z$ has outer mass zero iff
there is a nonnegative lower payoff $f$ of finite integral such that

$$
Z\ \leqslant\ \bigwedge_{n\geq0}\operatorname{open}(f>n).
$$

To see the forward direction, buy an open cover $U_n$ of $Z$ so cheaply
that $(n+1)\mu(U_n)\leq2^{-n}$. The sum
$f=\sum_n(n+1)\mathbf 1_{U_n}$ costs at most two and exceeds every
finite threshold on $Z$. The reverse direction is the integral tail
bound. The witness may cover other exceptions too. [Equality with the infinite locus](EXACT_EXCEPTIONS.md)
holds for some such game precisely when the null region $Z$ is
a countable intersection of open sublocales. The same condition lets
one bounded price remove exactly $Z$ and its parts on a finite faithful
fitted base. On the random coin locale even the smallest dense
sublocale has **no nonempty part** with this presentation.

Thus an adversary permitted a countable portfolio of positive tests with
finite total expected cost can force unbounded payout on precisely the
*class* of null regions, in the sense of containment above. This is a
static portfolio. Predictability, self-financing trades and effectiveness
would be additional requirements. See
[the proof and its continuous version](../LocaleLean/Integration/NullSublocale.lean).

**Proved for a finite valuation on a fitted base.** For each prescribed
sequence $Z_0,Z_1,\ldots$, the following are equivalent.

1. Every $Z_i$ has outer mass zero.
2. There is one lower payoff $0\le f\le1$ such that adjoining a continuous
   real version of its signed class makes every $Z_i$ pull back to bottom.
3. The fixed full conditioning refinement, which decides every old open,
   makes every $Z_i$ pull back to bottom.

Here is why one bounded price suffices. Take decreasing old opens $U_n$
containing all the $Z_i$, with $\mu(U_n)<1/(n+1)$. Use small summable
budgets for the individual $Z_i$ and intersect the successive covers.
Ask to see the real price of

$$
f=\sup_{n\geq0}\left(1-\frac{1}{n+2}\right)\mathbf 1_{U_n}.
$$

Two different rational thresholds in the gap just below the $n$th
height both give exactly $U_n$. A continuous real separates those cuts,
so each $U_n$ acquires an open complement $V_n$. Their union has full
mass and the new law is faithful, hence they cover. On each $V_n$ every
$Z_i$ is impossible. This time we may use the open cover.

This proof spends *resolution*. Close to one, increasingly fine questions
about a single real reveal increasingly late stages. A unit interval
display can supply infinitely many tests. It need have no implementation
from a finite prefix. See
[the staircase and both converses](../LocaleLean/Integration/BoundedPrice.lean).

## How much does one observation reveal?

**Proved.** Decide a finite collection of old opens by adjoining their
indicator prices. On a faithful finite fitted base the inverse image
reflects **every** sublocale inclusion,

$$
b^*A\le b^*B \quad\Longleftrightarrow\quad A\le B.
$$

In particular every nonempty null part survives every finite list.
This applies to indicators of original opens. An arbitrary real-valued
price can encode far more than one yes-or-no decision.

For one extra decision about $U$, every new report agrees with an old
one on either side of the decision. Hence its meet and join with $U$
both lift to old reports. Any new equality on the inverse image of $Z$
would give both corresponding equalities in the original quotient by
$Z$. Having the same meet and the same join with $U$ forces equality
by distributivity. Iterate this argument finitely. See
[the general reflection lemma](../LocaleLean/Integration/ReflectSublocales.lean)
and [finite decisions](../LocaleLean/Integration/FiniteDecisions.lean).

### Rarely needing a large answer

Fix a nonempty null $Z$ on that base and any $\varepsilon>0$. Choose a
decreasing sequence of old alarms $E_n$ covering $Z$ with
$\sum_n\mu(E_n)<\varepsilon$. Making them all decidable gives the
discrete report

$$
K=\text{first }n\text{ for which }E_n\text{ is silent}.
$$

The map is total. Its tails are exactly the old alarms on the refined
space. Write $\lambda$ for the new valuation. Then

$$
\lambda(K>n)=\mu(E_n)>0\quad\text{for every }n,\qquad
\sum_{k\ge0} k\,\lambda(K=k)
=\sum_{n\ge0}\lambda(K>n)<\varepsilon .
$$

The tail formula follows by countable additivity, exchanging two
nonnegative sums. All alarm decisions can be read from $K$.
The inverse image of $Z$ is empty because every possible answer
certifies the silence of one alarm covering $Z$. Any *fixed finite list*
of those decisions leaves $Z$ nonempty. The full report has arbitrarily
small mean and unbounded range. With a normalized law, even the
probability of reporting anything other than zero is below $\varepsilon$.

The mean here measures the integer printed on the display. It says
nothing about the effort of computing a value, the physical cost of a
measurement or a numerical bound on the time to convergence.
[The discrete formula](../LocaleLean/Integration/DiscreteCost.lean) and
[the small-mean construction](../LocaleLean/Integration/DeadlineIndex.lean)
also work for the convergence patches in [almost sure laws](ALMOST_SURE_LAWS.md).

## The observer must be allowed to depend on the exception

**Proved on the random fair-coin locale.** Fix any countable family of
signed $L^1$ prices. Given $\varepsilon>0$ there is an **old** open alarm
$U$ of mass below $\varepsilon$ which meets every nonzero report even
after these prices have become continuous. Thus quiet forever is worth
more than $1-\varepsilon$, while the largest open certifying it is empty.

Enumerate finite intersections of prefix reports and rational interval
tests on the prices. For each nonzero intersection, some old cylinder of
arbitrarily small mass meets it, since cylinders at any given depth cover
the whole space. Spend a summable budget on one cylinder per intersection.
Their union is the alarm.

Take a sequence of these alarms with costs tending to zero and meet
their open sublocales. This gives one old null $Z$ with a dense, nonempty
inverse image. In symbols, suppressing the base map from the notation,

$$
\begin{aligned}
&\forall (Z_i)_{i\in\mathbb N}\text{ null},\quad
  \exists\, 0\le f\le1,\quad \forall i,\ b_f^*Z_i=\bot,\\
&\forall (s_i)_{i\in\mathbb N}\text{ prices},\quad
  \exists Z\text{ null},\quad b_s^*Z\ne\bot\text{ and is dense}.
\end{aligned}
$$

A countable board can approximate every price in mean and still fail to
decide certain bets of arbitrarily high value. The two quantifier orders
explain why there is no conflict with the single-price theorem. See
[the alarm, certificate and surviving sublocale](../LocaleLean/Integration/CountablePrices.lean).
