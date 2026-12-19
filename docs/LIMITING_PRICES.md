# Which probability laws can be imitated at zero?

Here are three experiments with decreasing reports of positive mass.
In each case their mass tends to zero. Each experiment asks for a law
that gives the limiting prices of **all fixed clopen bets**.

| Reports | Where the bets live | Possible limiting probability σ-valuations as the approach varies |
|---|---|---|
| The [rare-block average](CONDITIONING_AT_ZERO.md#one-exception-two-opposite-bets) exceeds $n$ | Random fair-coin locale | Every probability law on this locale |
| The first $n$ tosses [agree](JOINT_RANDOMNESS.md) | Product of two individually random locales | Exactly the laws of copying one stream |
| The first $n$ tosses agree | Random quotient for the independent pair | None, even if we ask only the fixed matching-prefix questions |

The first row is especially revealing. The limiting region is nonempty,
dense and null. It cannot carry a probability σ-valuation of its own.
Yet **every** ambient law can be imitated on the decidable questions
by conditioning on a suitable sequence approaching this very region.
One can even keep the original fair prices exactly right for every
$n$-toss bet at stage $n$.

In the second row the limiting region is a closed null copy of an
entire random coin locale. It has laws of its own. In the third row
the limiting region is empty. A new decidable bet has prices alternating
between $1/3$ and $2/3$ under the usual matching experiment.

## What varies in an approach?

Fix a finite σ-valuation $\mu$ on a fitted σ-frame $X$. Write
$O(A)$ for the open sublocale specified by an open $A$. Start with
decreasing open reports $U_n$ such that

$$
Z=\bigwedge_n O(U_n),\qquad \mu^*(Z)=0.
$$

An **approach** is a decreasing sequence of opens $V_n$ satisfying

$$
\mu(V_n)>0,\qquad V_n\le U_n,\qquad
\forall n\ \exists k,\quad U_k\le V_n.
$$

These conditions mean the two sequences generate the same filter of
reports. In particular they have the same meet $Z$. The order of
reports is the order on the original opens, including distinctions
between equal-mass opens. There is no assumption that the $U_n$
form a basis for all neighborhoods of $Z$.

For an open question $A$ set

$$
q_n(A)=\frac{\mu(V_n\wedge A)}{\mu(V_n)}.
$$

The sequence $V$ is chosen once. The question $A$ is held fixed
while $n$ tends to infinity. We seek a probability σ-valuation $\nu$
on $X$ such that $q_n(A)\to\nu(A)$ for every clopen $A$. An open
is clopen when it has an open complement. This need not mean that
there is a uniform finite time by which the answer is known.

## The limit criterion

Assume two additional properties.

* Increasing finite observations $P_m$ generate the opens. Each open is a
  countable join of questions, each decided by some finite observation.
* There are finite open partitions with all cell masses arbitrarily
  small. They may be different from the $P_m$.

**Proved.** A probability σ-valuation $\nu$ can be obtained in the sense
above if and only if

$$
\boxed{\qquad
\forall j,W,\qquad
\nu(W)>0\ \Longrightarrow\ \mu(U_j\wedge W)>0 .
\qquad}
$$

Here $W$ ranges over opens. Every question with positive target price
must remain possible with positive original mass at every stage.
[LimitCriterion](../LocaleLean/Integration/LimitCriterion.lean)
proves both directions. It also gives a sharper condition for matching
finite prices exactly.

### Do the limits have to form a law?

**Yes for clopens under these hypotheses.** If each individual clopen
price converges, the limits automatically give a unique probability
σ-valuation. It suffices here that clopens generate the opens. The
proof uses the first successful ticket in a countable cover to rule out
loss of mass in the limit. A [preselected countable list](COUNTABLE_TESTS.md)
of clopens can give a very different answer, even when the list includes
all prefix bets.

### Geometry of the criterion

Take the generalized closure of each report after restricting it to
the original random sublocale, then intersect the results.

$$
K=\bigwedge_j
\operatorname{cl}\bigl(O(U_j)\wedge\operatorname{Ran}(\mu)\bigr).
$$

Generalized closure here means the meet of the closed sublocales
containing a region. The library uses `genClosure` for this operation.
The **adherence** $K$ depends only on the filter of reports. The
boxed condition is equivalent to

$$
\operatorname{Ran}(\nu)\le K.
$$

To see why, let $F(W)$ be the closed complement of $O(W)$. We have

$$
\begin{aligned}
O(U_j)\wedge\operatorname{Ran}(\mu)\le F(W)
   &\iff \mu(U_j\wedge W)=0,\\
\operatorname{Ran}(\nu)\le F(W)
   &\iff \nu(W)=0.
\end{aligned}
$$

The criterion says that every closed upper bound in the first line
is also one in the second. This is precisely the closure operation.
The proof in [Adherence](../LocaleLean/Integration/Adherence.lean)
uses finite mass and fittedness. The extra partition hypotheses
enter when constructing the approach.

There are two operations whose order matters here. To get $Z$, intersect
the original reports. To get $K$, close each restricted report before
intersecting. At the rare-block exception each restricted report is
dense, so $K=\top$. For clopen reports when $\mu$ has full support,
$K=Z$. This gives the contrast between the first and second rows.

### When can the finite prices already be exact?

Require $q_n(A)=\nu(A)$ for every $A$ decided by $P_n$ at every $n$.
There is exactly one extra condition. For every cell $B$ of any $P_m$,

$$
\nu(B)=0\quad\Longrightarrow\quad
\exists k,\quad \mu(U_k\wedge B)=0.
$$

A cell cannot cost exactly zero inside $V_m$ if every later $U_k$
still buys some of it. Together with the boxed criterion this is
sufficient. On the dense rare-block example it means that $\nu$ must
give positive mass to every nonempty open. In particular the fair law
qualifies. See [DenseLimits](../LocaleLean/Integration/DenseLimits.lean).

## How to construct the reports

Suppose we are at stage $n$ and the previous report contains $U_j$
for some $j\ge n$. Let $B_1,\ldots,B_s$ be the cells of $P_n$.
Choose $d>0$ small enough that

$$
d\,\nu(B_i)\le\mu(U_j\wedge B_i)
\qquad\text{for all } i.
$$

There are only finitely many constraints. The boxed condition ensures
every one with positive target has room. Fix any $\varepsilon_n>0$.
Choose $k\ge j$ so late that $\mu(U_k)<d\varepsilon_n$.
Inside each $U_j\wedge B_i$, retain the smaller $U_k\wedge B_i$ and
choose an open of mass exactly

$$
m_i=\max\{d\,\nu(B_i),\,\mu(U_k\wedge B_i)\}.
$$

Why is that last choice possible? Between nested opens $B\le R$,
choose a target $t$ between their masses. Use a partition of cell mass
at most $\delta$ and add the parts of $R$ in successive cells to $B$.
The last value before overshooting misses $t$ by at most $\delta$.
Repeat, keeping what we already have and taking $\delta$ to zero.
Countable continuity gives the exact mass on the increasing union.
[SmallCells](../LocaleLean/Integration/SmallCells.lean) proves this
without choosing points or assuming a spatial representation.

Take the union of the chosen opens over the cells to obtain $V_n$.
We have $U_k\le V_n\le U_j$, so the next step can start with $k+1$.
The total mass lies between $d$ and $d+\mu(U_k)$. On every question
$A$ decided by $P_n$,

$$
q_n(A)\ \ge\ \frac{\nu(A)}{1+\varepsilon_n}.
$$

The same bound for the complement gives the other side. When the
condition for exact prices holds, choose $k$ so that the inner mass of
each cell is already at most its target. Then $m_i=d\,\nu(B_i)$ for
every cell. See [CalibrateCells](../LocaleLean/Integration/CalibrateCells.lean)
and [TargetPrices](../LocaleLean/Integration/TargetPrices.lean).

### From finite observations to every clopen

Take $\varepsilon_n\to0$. Each finitely decided question stays decided
by all later observations. Approximate an arbitrary open $W$ from
below by an increasing sequence of finitely decided questions. For
each $t<\nu(W)$ one of them already has target mass greater than
$t$. Eventually $q_n(W)>t$. Thus

$$
\liminf_n q_n(W)\ge\nu(W).
$$

For a clopen, applying this to both sides gives convergence. Conversely,
convergence on all clopens implies the same lower bound, since every
finitely decided question is clopen. If $U_j\wedge W$ has mass zero,
every sufficiently late conditional price of $W$ is zero. This proves
necessity of the boxed condition.
[ClopenLimits](../LocaleLean/Integration/ClopenLimits.lean) gives
the argument using strict inequalities.

## Why convergence on all opens cannot give a law

**Proved for any finite law on a fitted base.** Even without the
partition hypotheses, no probability σ-valuation can give the limits
of $q_n(W)$ on **all** opens $W$ along such an approach.

1. Each open of full $\mu$-mass has price one in every $V_n$.
   A purported limit law $\nu$ must give it full mass. The
   [change of law theorem](CHANGE_OF_LAW.md) then makes every
   $\mu$-null sublocale $\nu$-null. In particular $\nu^*(Z)=0$.
2. Every fixed $U_j$ eventually has price one since $V_n\le U_j$
   for $n\ge j$. Thus $\nu(U_j)=1$ for every $j$. Continuity from
   above on the decreasing open sublocales gives $\nu^*(Z)=1$.

This argument rules out a law. One might still wonder whether every
individual price could settle down, with only countable additivity
lost in the limit. The next theorem rules that out on a base generated
by clopens.

## One cheap open bet must swing

**Proved.** Let $\mu$ be finite on a σ-frame generated by clopens. Fix
**any** decreasing sequence of opens $V_n$ of positive mass with
$\mu(V_n)\to0$. For each budget $b>0$ and tolerance $\varepsilon>0$
there exists **one open** $W$ with

$$
\mu(W)<b,\qquad \limsup_n q_n(W)=1,\qquad
q_n(W)<\varepsilon\quad\text{arbitrarily late}.
$$

In particular this applies to every approach above. It needs neither
small partitions nor a countable generating filtration. The order of
choices matters. One first sees the sequence, then chooses a single
bet that works for the rest of the experiment. A different sequence
can require a different bet.

### Where the swings come from

Fix an unbounded set of future stages $P$, a high threshold $t<1$
and a small number $\delta>0$. We can find an arbitrarily late report
$V_j$ and a clopen $C\le V_j$ with price above $t$ at $j$ but below
$\delta$ at arbitrarily late stages in $P$.

Suppose every such $C$ eventually cost at least $\delta$ along $P$.
Start by buying a clopen inside $V_j$ with price above $(1+t)/2$.
A sufficiently late report $V_m$ costs less than $(1-t)/2$ at $j$.
Inside it we can repeat the construction. For any finite number of
steps, subtract the later clopens from each earlier one. This leaves
the earlier price above $t$ because all the pieces removed lie inside
that one cheap later report. The resulting bets are disjoint. Along
$P$ they would eventually cost more than one in total. This proves
[the clopen step](../LocaleLean/Integration/PriceSwings.lean).

Now start far enough out to meet the original budget. Add such clopens
one by one, taking $t$ to one. At each step keep an unbounded set
of times where the sum so far is still below a bound $a<\varepsilon$.
Take $\delta=(\varepsilon-a)/2$ and reserve one of the new low times.
Put **all** future additions inside a later report that costs less
than $\delta$ at that reserved time. This preserves the low quote,
and adding opens preserves every high quote. Their countable union is
the desired bet. [OpenOscillation](../LocaleLean/Integration/OpenOscillation.lean)
formalizes the construction.

### Can the same open come arbitrarily close to both endpoints?

Sometimes the tolerance has to be chosen first. In the fair rare-block
experiment one can keep **every** $n$-toss price exactly fair at stage
$n$. Every fixed clopen price tends to its original value. The lower
bound on open prices proved above gives

$$
\liminf_n q_n(W)\ \ge\ \mu(W).
$$

If $\mu(W)=0$, the price is always zero. Otherwise the price eventually
exceeds $\mu(W)/2$. So no one open has both zero and one as limit
points. Yet for each desired tolerance an open with swings that large
exists. For example, we can require an original cost below $10^{-9}$
and a recurring price below $10^{-12}$, together with prices
arbitrarily close to one. The theorem makes no claim about how soon
we see any of these prices.

The [parity bet](JOINT_RANDOMNESS.md#why-one-extra-question-changes-the-answer)
shows a different possibility. After taking the joint random quotient,
even a clopen can have oscillating prices. In fact there are
[predicates on the first disagreement](COUNTABLE_TESTS.md#a-single-schedule-for-every-binary-pattern)
whose prices approach **both** endpoints along subsequences.

## What does a limiting answer tell us?

In the dense example, fair prices for every finite question are
compatible with reports forcing an arbitrarily large rare-block payout.
An observer who sees only the limiting clopen prices cannot tell that
this conditioning has taken place. The diagonal example has a stricter
answer. Agreement through each finite stage is itself clopen and forces
the limiting law to be a copy. A specified marginal then fixes the law.

One still has to decide which experiment generated the evidence.
A law on the region, a law approximated on ambient clopens and a rule
for prices on all open questions impose different constraints. The
[finite betting analysis](CONDITIONING_AT_ZERO.md#what-if-we-require-only-finite-coherence)
examines what survives when even countable continuity is relaxed.

A useful next test would restrict how a report may be obtained. The
construction above can choose an arbitrary open of a prescribed real
mass. A protocol limited to a fixed number of additional tosses, a
computable stopping rule or a specified symmetry has fewer choices.
Which limits survive those restrictions?
