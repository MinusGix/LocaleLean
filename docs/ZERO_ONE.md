# Which parts of a space can be invariant?

A Vitali set is a set of reals built to respect a countable dense group of
translations. As a set it can avoid its own translates. As a sublocale it
cannot, and [every piece of a Vitali partition](EUCLIDEAN_MEASURE.md)
contains the same random part. This page explains why. The random part is
contained in **every** invariant sublocale that is not null.

All the results have Lean proofs. No claim of priority is intended.

## Three kinds of invariant sublocale

Let $Q$ be a countable dense group of translations of $E=\mathbb R^n$,
$n\ge1$, and let $Z$ be any sublocale fixed by $Q$. Exactly one of the
following holds.

1. $Z$ is empty.
2. $Z$ is null and contains the smallest dense sublocale $D$.
3. $Z$ contains the random part $R$, so
   $\lambda^*(Z\wedge U)=\lambda(U)$ for every open $U$.

Here $R$ identifies opens that agree almost everywhere. Both bounds are
attained, and $D<R$ (`densestSub_lt_aeSub`).

* $D$ is the least nonempty invariant sublocale (`isLeast_dense`).
* $R$ is the least invariant sublocale that is not null (`isLeast_random`).

So the translations, together with the knowledge of which sublocales are
null, determine the random part. The numerical values of the measure are
not needed. Neither $D$ nor $R$ depends on the choice of $Q$, and both are
fixed by every isometry.

The second kind has a least member but no maximal one (`not_maximal_null`).
Adding one more orbit of $Q$ keeps a sublocale null and invariant, and a
sublocale that contains every orbit is the whole space.

One consequence is that two nonempty invariant sublocales always overlap. Two
that are not null overlap in full measure, and so does any family of them,
of any size. Sets behave differently. The cosets of $Q$ are pairwise
disjoint invariant sets.

## No Vitali sublocale

**Theorem** (`null_of_null_overlaps`). If the translates of a sublocale $Z$
by a dense group have null pairwise overlaps, then $Z$ is null.

Infinitely many translates of a bounded part of $Z$ fit in one ball, and the
measure adds up over null overlaps. This is the usual argument that a
Vitali set is not measurable. For sublocales it has no exceptions. A
countable group cannot then cover the space with the translates of $Z$,
since a countable join of null sublocales is null.

In the other direction, the translates of any sublocale that is not null
do cover the random part (`random_le_translates`).

## Ergodicity in general

Let $X$ be a second countable space whose opens are fitted, for example any
second countable regular space, with a locally finite Borel measure $\mu$.
The measure may be infinite. Write $R_\mu$ for its random part.

**Theorem** (`ergodicSMul_iff`). Let a countable group act by
homeomorphisms that preserve $\mu$, with $\mu$ outer regular. The action is
ergodic exactly when every invariant sublocale is null or contains $R_\mu$.

Ergodicity is a statement about invariant *measurable* sets. The theorem
extends it to all invariant sublocales, including those with no points and
those spanned by nonmeasurable sets. For one map there is a similar
statement.

**Theorem** (`ergodic_iff`). Let $\mu$ be finite and outer regular, and let
$f$ be continuous and measure-preserving. Then $f$ is ergodic exactly when
every sublocale that $f$ maps into itself is null or contains $R_\mu$.

For example, multiplication by $n\ge2$ on the circle is ergodic, and it has
many invariant closed sets. All of its invariant sublocales obey the zero-one
law (`UnitAddCircle.times_zero_one`).

The topological version needs no measure and no fittedness.

**Theorem** (`isMinimal_iff`). A countable group of homeomorphisms has only
dense orbits exactly when every nonempty invariant sublocale is dense.

| | Hypothesis on the action | Least invariant sublocale |
|---|---|---|
| Topology | every orbit is dense | the smallest dense one, among the nonempty |
| Measure | ergodic | the random part, among those not null |

## The proof

Suppose $Z$ is invariant and does not contain $R_\mu$. By fittedness some open
$U\ge Z$ has a complement of positive measure. Every translate of $U$
also contains $Z$. The intersection $G$ of the translates, taken as a set of
points, is a $G_\delta$ and is invariant. It is not conull, so by ergodicity
it is null.

It remains to pass from the set $G$ back to the sublocale $Z$. That is the
**null $G_\delta$ criterion** (`outerSub_eq_zero_of_iInter`): if $Z$ lies below
countably many opens whose intersection as a set is null, then $Z$ is null.
Inside an open set of finite measure, finite intersections of the $U_i$ are
open neighbourhoods of $Z$ and their measures tend to zero. An increasing
sequence of such open sets covers the space.

So the invariant sublocale need not be measurable in any sense. It is
enough that its open neighbourhoods are.

For translations of $E$, ergodicity is `ergodic_of_dense`. Mathlib's theorem
that dense actions are ergodic assumes a finite measure, so this uses the
[Steinhaus argument](EUCLIDEAN_MEASURE.md#infinitely-many-disjoint-sets-each-of-full-measure)
instead.

## Without points

The proof above uses points once, to say that $G$ is null. All that matters
about $G$ is that the finite intersections shrink to measure zero, and this
can be said about opens directly. Neither points nor a measure algebra is
needed.

Let $X$ be any fitted σ-frame with a σ-valuation $\mu$, possibly infinite.
Let $(f_i)$ be a family of maps from $X$ to itself, of any size, closed under
composition and containing the identity. The maps need not be invertible or
preserve $\mu$. A sublocale $Z$ is *stable* if every $f_i$ sends it into
itself.

**Theorem** (`exits_iff`). The following are equivalent.

1. Every stable sublocale is locally null or contains the random part.
2. For every open $U$ that is not of full measure, and every open $V$ of finite
   measure,

$$
\inf_{F\ \text{finite}}\ \mu\Bigl(V\wedge\bigwedge_{i\in F} f_i^*U\Bigr)=0 .
$$

The second condition says that $U$ is eventually left. The infimum is the
measure of the part of $V$ that never leaves $U$ (`outerSub_core`), and that
part is a sublocale even when it has no points. *Locally null* means null
inside each open of finite measure. The random part is the join of the random
parts of the finite restrictions of $\mu$. It is the usual $\mathrm{Ran}(\mu)$
when $\mu$ is finite (`randomPart_eq_ran`), and it is $R_\mu$ for a locally
finite Borel measure on a second countable space (`randomPart_ofMeasure`).

For one map and a finite $\mu$ this reads: the chance of staying in $U$ for $n$
steps tends to zero (`one_map_iff`). On a space that gives a description of
ergodicity by open sets alone.

**Theorem** (`ergodic_iff_exits`). With the hypotheses of `ergodic_iff`, the
map $f$ is ergodic exactly when, for each open $U$ with $\mu(U)<\mu(X)$,

$$
\mu\bigl(U\cap f^{-1}U\cap\dots\cap f^{-(n-1)}U\bigr)\longrightarrow0 .
$$

### Random coins

The [space of random fair coin sequences](COIN_FREQUENCIES.md) has no points at
all, so there are no orbits to follow. Its measure is faithful, so its random
part is everything. Three classical laws hold for arbitrary regions $Z$ of it,
with no measurability assumption. In each case $Z$ is null or is the **whole**
space.

| Law | Assumption on $Z$ | Lean |
|---|---|---|
| Kolmogorov | stable under flipping any finite set of coins | `tail_zero_one` |
| Hewitt–Savage | stable under swapping any two coins | `exchangeable_zero_one` |
| Shift | sent into itself by **one** nonzero shift of $\mathbb Z$ | `shift_zero_one` |

For sets one can only conclude that the measure is zero or one, since a point
can always be removed.

These follow from a criterion of independent use (`zero_one_of_unique`). If
$\mu$ is the only invariant law of its mass whose random part lies in that of
$\mu$, then every stable sublocale is null or contains the random part. To see
this, condition $\mu$ on a stable $Z$ that is not null. The result is again
invariant, so it is $\mu$, and every open neighbourhood of $Z$ has full
measure. For coins the uniqueness was already known.

There is also a topological consequence. On the space of all coin sequences a
shift has fixed points, for example the constant sequences. On the random
space every nonempty region that a shift sends into itself is dense
(`shift_dense`). This holds for any faithful measure with the zero-one law
and countably many maps (`isDense_of_zero_one`). The converse is
[false](#minimal-but-not-ergodic). The least such region is the
smallest dense sublocale $D$, which is null (`shift_isLeast`,
`densest_null`). So the three kinds from the start of this page reappear, with
the third reduced to a single region.

## Minimal but not ergodic

On a faithful space the zero-one law makes every nonempty stable sublocale
dense. The converse is false.

Take two coins with different bias $p\ne q$, both strictly between zero and
one. Let $R_p$ and $R_q$ be the random parts of the two laws on the space of
sequences, and let $X_{p,q}=R_p\vee R_q$ carry the law
$\mu=\mu_p+\mu_q$. This law is faithful on $X_{p,q}$, and a shift
preserves it.

**Theorem** (`minimal_not_ergodic`). Every nonempty region of $X_{p,q}$ that
the shift sends into itself is dense. The region $R_p$ is one of them, and it
has exactly half of the measure.

The shift is ergodic for each coin separately (`ergodic_shift`), which leaves
few possible masses. A stable region is null, has the mass of one coin, or is
the whole space (`either_cases`).

Nothing here is special to coins. Let $f$ preserve two finite laws $\mu$ and
$\nu$ on a fitted σ-frame, each with the zero-one law. Suppose they have the
same null opens and different random parts. Then the same description holds on
$R_\mu\vee R_\nu$ (`joint_dense`, `joint_not_zero_one`, `joint_cases`). The
reason is short. If an open $U$ is sent into itself, then each law gives it
measure zero or full measure. The laws agree about which opens are null, so
$U$ is empty or everything. Density only looks at opens, and a region like
$R_\mu$ is not open.

It follows that the two random parts overlap densely, although the overlap is
null for both laws (`overlap_dense`, `overlap_null`).

## When do random parts meet?

As sets, two mutually singular laws can be carried by disjoint sets. Their
random parts may still have to meet.

**Theorem** (`ran_inf_ne_bot_iff`). Let $f$ preserve two finite nonzero laws on a
fitted σ-frame, each with the zero-one law. Their random parts meet exactly when
the laws have the same null opens.

So two ergodic laws are related in one of three ways. The random parts are
equal, or they are disjoint, or they overlap in a dense null part of
$R_\mu\vee R_\nu$. On a second countable space, having the same null opens means
having the same support.

Without any dynamics there is a criterion for a family of finite measures
$(\mu_i)$ of any size, on a second countable space with fitted opens.

**Theorem** (`iInf_ran_ne_bot_iff`). The meet $\bigwedge_i R_{\mu_i}$ is nonempty
exactly when there is a nonempty closed set $F$ such that every open set that
meets $F$ meets it in positive $\mu_i$-measure, for every $i$.

The common part of all coins with bias strictly between zero and one is the case
where $F$ is the whole space. A point mass and a law without atoms never meet.

The same closed sets determine the whole meet, and not just whether it is empty.

**Theorem** (`iInf_ran_eq_sSup`). The meet $\bigwedge_i R_{\mu_i}$ is the join of
the smallest dense parts of all such $F$.

So two families have the same common part when they charge the same closed sets
everywhere. There is a largest $F$, but in general it does not account for the
whole meet. For coins of every bias it is the full space, and the common part is
[strictly larger](COIN_FREQUENCIES.md) than its smallest dense part.

When the common part is null for one of the measures, there is nothing random in
it. Every finite measure whose random part lies there is zero
(`eq_zero_of_ran_le_iInf`).

## Infinite measures

The pointfree theorem `exits_iff` allows an infinite measure. What does the exit
condition say there? For countably many maps of a space, closed under
composition as before, it is a condition on measurable sets (`exits_iff_sets`): a set that every map sends into itself is null
or has null complement. The maps need not preserve the measure.

For one map this is more than ergodicity, which only speaks of sets with
$f^{-1}S=S$.

**Theorem** (`exits_iff_ergodic_and_conservative`). Let $f$ be continuous and
preserve a locally finite, outer regular measure on a second countable space with
fitted opens. Every open that is not of full measure is eventually left exactly
when $f$ is ergodic **and** recurrent.

Recurrent means that a set of positive measure always contains a point that
returns to it. (The usual name is *conservative*.) A finite measure
forces this, by Poincaré's theorem, so nothing was visible before. Adding one on
the integers is ergodic for counting measure, but a positive integer stays
positive (`int_not_exits`).

For a countable group the condition is ergodicity (`exits_iff_ergodicSMul`),
since a group can always go back. Between the two lies a set of translations of
$\mathbb R^n$ that is countable, dense and closed under addition, but need not
contain inverses. It leaves every open of less than full measure
(`exits_of_dense`). So it satisfies the zero-one law for sublocales that it
only sends into themselves (`zero_one_submonoid`).

### Random Euclidean space

Identify two opens of $\mathbb R^n$, $n\ge1$, if they agree almost everywhere.
The result is a space with a faithful measure of infinite total mass and no points
(`Euclidean.randomVolume_top`, `Euclidean.random_no_points`). Let a set of
translations as above act on it.

* A region that they send into itself is null or the whole space
  (`Euclidean.random_zero_one`).
* If it is nonempty, it is dense (`Euclidean.random_dense`).

The same construction works for any valuation exhausted by opens of finite
measure (`SigmaValuation.random_zero_one`, `random_dense`).

### Two infinite laws

The description of two laws on one space carries over. Let $\mu$ and $\nu$ be
valuations on a fitted σ-frame, each exhausted by opens of finite measure. Take a
family of maps, closed under composition as before, that sends each random part
into itself. The maps need not preserve the valuations. Suppose that both
valuations satisfy the exit condition. Then, on $R_\mu\vee R_\nu$ with the law
$\mu+\nu$:

* A stable region is null, is everything, or contains one of the two random parts
  and is null for the other valuation (`pair_cases`).
* Different random parts are null for each other's valuation
  (`randomPart_null_of_ne`).

For countably many maps there is also a statement about density and one about meets.

* If the null opens agree, every nonempty stable region is dense (`pair_dense`).
* If $\mu\ne0$, the random parts meet exactly when the null opens agree
  (`randomPart_inf_ne_bot_iff`).

## Random walks

Toss a coin repeatedly, and move one step up or down the integers each time. Carry
the unread tosses along with the position. The walk becomes one continuous map
$T(\omega,n)=(\text{tail of }\omega,\ n\pm1)$ on $2^{\mathbb N}\times\mathbb Z$.
Count all positions equally, so that the measure is infinite. When does $T$
satisfy the exit condition?

The question makes sense for any Markov chain on a countable set $S$, driven by
independent samples $a$ from a law $m$: from $s$, move to $\varphi_a(s)$. The samples
may come from any second countable metrizable space, if each $a\mapsto\varphi_a(s)$
is continuous. The map need not preserve the measure.

**Theorem** (`exits_iff_visits`, `exits_iff_liouville`, `zero_one_iff_visits`,
`minimal_iff_visits`). The following are equivalent.

1. The chain eventually leaves every open of less than full measure.
2. From every state, almost surely every state is visited.
3. Every function $h:S\to[0,1]$ with $h(s)\le\int h(\varphi_a(s))\,dm(a)$ for all
   $s$ is constant.
4. On the random space of samples and states, every region that the chain sends into
   itself is null or everything.
5. On the same space, every nonempty region of this kind is dense.

For two coins, (5) was weaker than (4). For chains they agree.

The functions in (3) are called *subharmonic*. They are what a region leaves behind
when we forget the samples. If the chain cannot leave $Z$, then the measure of $Z$
over each state is such a function. If it is constant, $Z$ is independent of the
first $n$ samples for every $n$, and so $Z$ is null or everything. Conversely, start
at a state with $h(s)>\theta$. The chance that $h$ stays above $\theta$ forever is
at least $h(s)-\theta$ (`le_stay`), and staying there is a region that the chain
cannot leave.

**Theorem** (`walk_exits_iff`). The coin walk on the integers satisfies these
conditions exactly when the coin is fair.

For a fair coin, a function as in (3) is a bounded convex function on the integers,
which must be constant (`convex_const`). This also gives the classical fact that
the fair walk returns to its starting point infinitely often (`fair_returns`). If
heads is more likely than tails, let $r<1$ be the ratio of the two chances. The
function $1-r^{\max(n,0)}$ satisfies (3) and is not constant.

The random space of the fair walk has no points (`fair_no_points`) and
infinite measure. Any region of it that the walk sends into itself is null or
everything (`fair_zero_one`).

### Pólya's theorem

Now toss $d$ fair coins at each step, and move each of $d$ integer coordinates up or
down by one. The coordinates of a position are all even or all odd, and we take
these points as the states. For $d=2$ they form the usual plane grid, turned by 45
degrees, and the walk goes to one of the four neighbours (`plane_visits`). For
$d=3$ a step goes to one of the eight nearest points of the body-centred cubic
lattice.

**Theorem** (`Polya.zero_one_iff`, `Polya.minimal_iff`, `Polya.exits_iff`). On the
random space of tosses and positions, every region that the walk sends into itself
is null or everything exactly when $d\le2$. Every nonempty region of this
kind is dense exactly when $d\le2$.

So in dimension three some region of positive measure is sent into itself and is not
everything. An example is the set of all tosses and positions from which the origin is
never visited. The random space has no points in any dimension $d\ge1$
(`Polya.no_points`).

The proof first shows that a chain is recurrent exactly when some state $o$ leads to
every other state and the expected number of returns to $o$ is infinite
(`visits_iff_sum`). If there were a positive chance never to return, there would be a
last visit, and the chances of a last visit at time $n$ add up to at most one. For
the walk above, the chance to be back after $2n$ steps is $b_n^d$ with
$b_n=\binom{2n}{n}/4^n$, and

$$\frac1{4n}\le b_n^2\le\frac1{2n+1}\qquad(n\ge1).$$

The sum over $n$ is therefore finite exactly from $d=3$ on (`summable_back`).

### Nearest neighbours

The simple random walk on $\mathbb Z^d$ goes to one of its $2d$ nearest neighbours,
all equally likely. Its coordinates are not independent. The criterion with
subharmonic functions decides it without return probabilities.

**Theorem** (`simple_polya`, `simple_zero_one_iff`, `simple_minimal_iff`). For
$d\ge1$, the simple walk is recurrent exactly when $d\le2$. The zero-one law and
minimality on its random space hold in the same dimensions.

For $d\ge3$ consider

$$h(x)=1-(|x|^2+24)^{-1/4}.$$

It lies between zero and one, it is not constant, and it is at most the average of
its values at the $2d$ neighbours (`escape_grows`). So the walk is not recurrent.
The proof also bounds the chance of escape. Starting at $x$, the chance that the
walk never comes back to the origin is at least $h(x)-h(0)$.

For $d=1$ and $d=2$ the simple walk has the same averages as the coin walks above.

## Uncountably many states

Let the chain now move on a second countable metrizable space $S$. The steps
$\varphi_a(s)$ are continuous in $a$ and $s$ together. Fix a locally finite measure
$\pi$ on $S$ to take the place of counting. It need not be preserved. We only ask
that no null set is entered with positive probability from a set of states of positive
measure (`Nonsingular`).

The equivalence survives, with "almost every state" in place of "every state".

**Theorem** (`zero_one_iff_visitsAE`, `exits_iff_liouvilleAE`). The following are
equivalent.

1. On the random space of samples and states, every region that the chain sends into
   itself is null or everything.
2. From almost every state, every given **measurable** set of positive measure is almost
   surely visited.
3. Every measurable $h:S\to[0,1]$ with $h(s)\le\int h(\varphi_a(s))\,dm(a)$ for almost
   every $s$ is constant almost everywhere.

What changes is minimality.

**Theorem** (`minimal_iff_visits_open`). Every nonempty region that the chain sends into
itself is dense exactly when, from almost every state, every given **open** set of positive
measure is almost surely visited.

For countably many states, all counted, every set is open and the two conditions agree.
One point in the proof is not obvious. An open set of samples and states may also
prescribe the next few samples. Visits to an open set $U$ of states must therefore be
followed by prescribed samples at some time. Let $g(s)$ be the chance that this never
happens. This $g$ is subharmonic. After each visit there is a fixed chance $p$ of success,
so $g\le(1-p)\sup g$ on $U$. Since $U$ is visited, the same bound holds almost
everywhere, and so $g=0$ (`visits_box`).

### Walks along an action

Let a countable group act on $S$ by maps that respect null sets, and let a recurrent
random walk on the group move the points of $S$.

**Theorem** (`along_iff_ergodic`). The walk satisfies the three conditions exactly when the
action is ergodic.

The proof restricts $h$ to one orbit at a time. There it is a bounded subharmonic function
on the group, and so it is constant.

The simplest case is one homeomorphism $f$ with ergodic powers. Flip a fair coin and apply
$f$ or $f^{-1}$. This always satisfies the zero-one law (`flip_zero_one_iff`), even if $f$ itself
does not because it is not recurrent. Adding one on the integers is the example from
above, and going back and forth turns it into the fair walk.

### Two steps on the line

Let $a/b$ be irrational. Move a real number by $a$, $-a$, $b$ or $-b$, all equally
likely. Each orbit is a dense copy of $\mathbb Z^2$, on which this is the simple walk in the
plane. By Pólya's theorem that walk is recurrent, so from *every* real number every
nonempty open set is almost surely visited (`line_visits_open`).

* For every locally finite measure that the two translations respect, the walk on the random
  space is minimal (`line_minimal`).
* The zero-one law holds exactly when the two translations are ergodic for the measure
  (`line_zero_one_iff`). Lebesgue measure is an example (`line_zero_one`).
* Add to Lebesgue measure a finite measure that charges exactly the points $ma+nb$. Then
  the zero-one law fails (`line_not_zero_one`). A walk that starts elsewhere comes
  arbitrarily close to these points, but it never hits one.

So one walk is minimal for all these measures, and the measure decides whether the
zero-one law holds.

## Steps in Euclidean space

Take vectors $v_1,\dots,v_d$ in $\mathbb R^n$. Move a point by one of the vectors
$\pm v_i$, all $2d$ moves equally likely.

**Theorem** (`walk_zero_one_iff`, `walk_minimal_iff`). For Lebesgue measure the zero-one law and
minimality are equivalent. Both hold exactly when

* the sums $\sum m_iv_i$ with integers $m_i$ are dense, and
* $n\le2$.

The dimension of the space decides, and the number of steps does not matter. This is
different from what happens on a single orbit. Take three numbers $a,b,c$ without rational
relations and move a real number by $\pm a$, $\pm b$ or $\pm c$. Each orbit is a copy of
$\mathbb Z^3$, on which the walk is not recurrent. Still, the following hold
(`independent_steps`).

* The zero-one law holds on the random space of samples and real numbers.
* From every real number, every nonempty open set is almost surely visited.
* From every real number, some point of its orbit is missed with positive probability.

So the walk along an orbit runs off to infinity in $\mathbb Z^3$, while on the line it
keeps coming back to every interval.

### Why small dimensions work

Let $h$ take values in $[0,1]$ and be at most its average over the moves. Multiply this
inequality by $\chi^2h$ for a function $\chi$ of bounded support, and integrate. This gives
(`energy_bound`)

$$\sum_i\int\chi^2\,(h(x+v_i)-h(x))^2\,dx\;\le\;8\sum_i\int(\chi(x+v_i)-\chi(x))^2\,dx.$$

If there are functions $\chi$ that tend to one while the right side tends to zero, then $h$ is
invariant under every step (`invariant_of_cutoffs`). By ergodicity it is constant.

For $\chi$ take the average of $n$ tents. The $k$-th tent is one up to distance $2^k$ and zero
from distance $2^{k+1}$ on. If the ball of radius $r$ has measure at most $Cr^2$, each tent
contributes a bounded amount. The products of different tents are small, so the right side is at
most a constant times $1/n$ (`cutoff_energy`).

This argument needs neither translations nor a dimension.

**Theorem** (`growth_iff_ergodic`). Let $d$ invertible maps of a metric space preserve a
measure and move points by a bounded distance. Suppose that the ball of radius $r\ge1$
around some point has measure at most $Cr^2$. Then the walk that applies a random one of the
maps or its inverse satisfies the zero-one law exactly when the maps are jointly ergodic.

### Why large dimensions fail

From dimension three on there is a bounded function that grows on average and is not
constant. For the simple walk on $\mathbb Z^n$ it was $1-(|x|^2+24)^{-1/4}$. For other
steps we first change the coordinates. The vectors $v_i$ are the images of the unit vectors of
$\mathbb R^d$ under a linear map. Project the unit vectors to the orthogonal complement of its
kernel, which is a copy of $\mathbb R^n$. There the projected vectors $w_i$ satisfy
$\sum_i\langle x,w_i\rangle^2=|x|^2$ and $\sum_i|w_i|^2=n$ (`exists_tight`), and
$1-(|x|^2+40)^{-1/4}$ works as before (`tight_shrinks`).

This function is continuous, so it even rules out minimality. A small ball around the origin is
missed with positive probability from many starting points.

## Steps of finite mean

The last section used that a step and its negative are equally likely. On the line this is
not needed. Let $\xi$ be any random real number with $E|\xi|<\infty$, and add an independent copy
of $\xi$ at each step.

**Theorem** (`mean_zero_one_iff`, `mean_minimal_iff`). For Lebesgue measure the zero-one law and
minimality are equivalent. Both hold exactly when

* $E\xi=0$, and
* the group generated by the support of the law of $\xi$ is dense.

The recurrence of such walks is a classical theorem of Chung and Fuchs. The step may take a
continuum of values and have an infinite second moment.

### An example

Let $a,b>0$ with $a/b$ irrational. Go up by $a$ with probability $b/(a+b)$, and down by $b$
with probability $a/(a+b)$. The mean is zero, so the following hold (`two_sided`).

* The zero-one law holds.
* From every real number, every nonempty open set is almost surely visited.
* No point is ever visited twice, whatever the samples (`never_returns`).

The last statement is stronger than for the three steps above. After $n$ moves, $k$ of them up,
the walk has moved by $ka-(n-k)b$. This number determines $k$ and $n$.

### The proof

Let $h$ take values in $[0,1]$ with $h(x)\le E\,h(x+\xi)$. Then for every integrable weight
$\varphi\ge0$ (`mean_energy`)

$$\int\varphi(x)\,E\,(h(x+\xi)-h(x))^2\,dx\;\le\;\int|E\,\varphi(x-\xi)-\varphi(x)|\,dx.$$

To see this, expand the square and move the step from $h$ to $\varphi$ in the first term.

For $\varphi$ take the triangle of height one over $[-R,R]$. As $E\xi=0$, we may add
$\xi\varphi'(x)$ on the right. For a fixed step $v$, the function
$\varphi(x-v)-\varphi(x)+v\varphi'(x)$ vanishes unless $x$ is within $|v|$ of one of the
three corners. Its integral is at most $12v^2/R$, and also at most $12|v|$
(`lintegral_defect`, `lintegral_defect'`). The first bound tends to zero as $R$ grows. The
second allows us to pass to the limit under the expectation, and it needs only the first
moment (`triangle_change`).

So $h$ is invariant under almost every step. The numbers that leave $h$ invariant almost
everywhere form a group. Its closure contains the support, so this group is dense, and $h$ is
constant (`const_of_steps`).

If the mean is not zero, the strong law of large numbers sends the walk to one side. Then a half
line on the other side is missed with positive probability (`mean_zero_of_visits`).

## Steps in the plane

Now let $\xi$ be a random vector in a Euclidean plane with $E|\xi|^2<\infty$.

**Theorem** (`plane_zero_one_iff`, `plane_minimal_iff`). For Lebesgue measure the zero-one law
and minimality are equivalent. Both hold exactly when

* $E\xi=0$, and
* the group generated by the support of the law of $\xi$ is dense.

In that case every nonempty open set is almost surely visited from every point
(`addStep_everywhere`).

For example, take steps of length one in directions chosen uniformly and independently. This is
Pearson's random walk. The mean is zero by symmetry. Every complex number is a sum of numbers of
absolute value one (`closure_circle`), so the group is the whole plane. So the zero-one law
holds, and every open set is almost surely visited (`pearson`).

### The weights

The energy inequality of the last section holds in every dimension. It remains to find weights
for which the right side tends to zero.

First choose coordinates $L$ in which the covariance of $\xi$ is the identity
(`exists_unit_covariance`). This is possible because the steps do not stay in a line through zero:
otherwise the group would not be dense (`free_of_dense`).

In these coordinates let $q=|Lx|^2$, and for $S>1$ take the weight

$$\varphi_S(x)=\frac1{\log S}\left(\log\frac{S+q}{1+q}-\frac{S-1}{S+q}\right).$$

It is nonnegative and integrable, and it tends to one as $S$ grows. Its derivative in $q$ is

$$-\frac{(S-1)^2}{\log S\,(1+q)(S+q)^2}.$$

By Taylor's formula and $E\xi=0$, the difference $E\,\varphi_S(x-\xi)-\varphi_S(x)$ is half the
Laplacian of $\varphi_S$ in the new coordinates plus the average error. Both tend to zero in
mean (`plane_change`):

* The Laplacian has integral at most a constant times $1/\log S$ (`laplace_le`). This is where
  dimension two matters.
* The error of a step $v$ has integral at most a constant times $|Lv|^2$ for all $S$
  (`lintegral_gap`), and at most a constant times $|Lv|^3/\log S$ (`lintegral_gap'`). By the
  second bound it tends to zero for each step. By the first we may pass to the limit under the
  expectation, and this needs only the second moment.

The integrals over the plane reduce to integrals in $q$, where antiderivatives are explicit
(`radial`).

If the mean $\mu$ is not zero, the strong law of large numbers in the direction $\mu$ shows that
some half plane is missed with positive probability (`mean_zero_of_visits`).

## Questions

* In the plane there are recurrent walks whose steps have no second moment. Is there an energy
  argument for them?
* From dimension three on, every random walk that does not stay in a plane is known to run off
  to infinity, with or without moments. Is there a proof with subharmonic functions?
* When random parts meet in a null part, is there a useful measure of
  its size?

## Lean files

| File | Contents |
|---|---|
| [Invariant.lean](../LocaleLean/SigmaSublocale/Invariant.lean) | Action of homeomorphisms on sublocales, minimal actions |
| [ZeroOne.lean](../LocaleLean/Measure/ZeroOne.lean) | The null $G_\delta$ criterion and both ergodic theorems |
| [EuclideanZeroOne.lean](../LocaleLean/Measure/EuclideanZeroOne.lean) | Translations of Euclidean space |
| [CircleZeroOne.lean](../LocaleLean/Measure/CircleZeroOne.lean) | Multiplication on the circle |
| [PointfreeZeroOne.lean](../LocaleLean/Measure/PointfreeZeroOne.lean) | The law on a σ-frame, and its topological version |
| [ErgodicExit.lean](../LocaleLean/Measure/ErgodicExit.lean) | Ergodicity as a condition on open sets |
| [UniqueZeroOne.lean](../LocaleLean/Integration/UniqueZeroOne.lean) | The law from uniqueness of the invariant valuation |
| [CoinZeroOne.lean](../LocaleLean/Integration/CoinZeroOne.lean) | Regions of the random coin space |
| [BernoulliShift.lean](../LocaleLean/Measure/BernoulliShift.lean) | Bernoulli shifts are ergodic |
| [TwoErgodicLaws.lean](../LocaleLean/Integration/TwoErgodicLaws.lean) | Two ergodic laws on one faithful space |
| [MinimalNotErgodic.lean](../LocaleLean/Integration/MinimalNotErgodic.lean) | The counterexample with two coins |
| [RandomMeet.lean](../LocaleLean/Integration/RandomMeet.lean) | When random parts meet |
| [InfiniteExit.lean](../LocaleLean/Measure/InfiniteExit.lean) | The exit condition for infinite measures |
| [InfiniteRandom.lean](../LocaleLean/Integration/InfiniteRandom.lean) | Random spaces of infinite measure |
| [RecurrentChain.lean](../LocaleLean/Measure/RecurrentChain.lean) | Markov chains, subharmonic functions and recurrence |
| [RandomWalk.lean](../LocaleLean/Integration/RandomWalk.lean) | The random space of a chain, coin walks on the integers |
| [ReturnSum.lean](../LocaleLean/Measure/ReturnSum.lean) | Recurrence from the expected number of returns |
| [Polya.lean](../LocaleLean/Measure/Polya.lean) | Pólya's theorem for walks with independent coordinates |
| [PolyaExit.lean](../LocaleLean/Integration/PolyaExit.lean) | The zero-one law up to dimension two |
| [SimpleWalk.lean](../LocaleLean/Integration/SimpleWalk.lean) | The nearest-neighbour walk in every dimension |
| [GeneralChain.lean](../LocaleLean/Measure/GeneralChain.lean) | Chains on uncountable spaces of states |
| [GeneralWalk.lean](../LocaleLean/Integration/GeneralWalk.lean) | Their random spaces, zero-one law and minimality |
| [WalkAlong.lean](../LocaleLean/Integration/WalkAlong.lean) | Walks along an action, back and forth, two steps on the line |
| [Energy.lean](../LocaleLean/Measure/Energy.lean) | Subharmonic functions and cutoffs of small energy |
| [QuadraticGrowth.lean](../LocaleLean/Measure/QuadraticGrowth.lean) | The cutoffs on spaces of at most quadratic growth |
| [WalkGrowth.lean](../LocaleLean/Integration/WalkGrowth.lean) | The zero-one law on such spaces |
| [TightFrame.lean](../LocaleLean/Measure/TightFrame.lean) | Coordinates in which the steps behave like unit vectors |
| [WalkDimension.lean](../LocaleLean/Integration/WalkDimension.lean) | The criterion for Euclidean space, independent steps |
| [MeanEnergy.lean](../LocaleLean/Measure/MeanEnergy.lean) | The energy bound without symmetry, triangles on the line |
| [MeanWalk.lean](../LocaleLean/Integration/MeanWalk.lean) | Walks on the line with steps of finite mean |
| [LogWeight.lean](../LocaleLean/Measure/LogWeight.lean) | The logarithmic weights, bounds for Taylor's formula, radial integrals |
| [Covariance.lean](../LocaleLean/Measure/Covariance.lean) | Coordinates in which a random vector has unit covariance |
| [PlaneEnergy.lean](../LocaleLean/Measure/PlaneEnergy.lean) | The weights change little on average |
| [PlaneWalk.lean](../LocaleLean/Integration/PlaneWalk.lean) | Walks in the plane with finite second moment, Pearson's random walk |
| [TwoInfiniteLaws.lean](../LocaleLean/Integration/TwoInfiniteLaws.lean) | Two laws, finite or infinite, under a family of maps |
