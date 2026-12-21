# A continuous limit with no uniform patch

Ask a player two questions.

1. “When will the balance stop changing by more than a tenth of a coin?”
2. “Can you give me one report now that will let me answer the same
   question for **any** precision you ask for later?”

For the first question, wait for five consecutive heads. The same
procedure works for every requested precision, using a sufficiently
long run. The second question has **no successful report** on the
original random fair-coin locale. Even adding any finite list of
yes-or-no answers cannot give a cover of successful reports. One
integer-valued observation can, with mean as small as we please.

All of this happens for a bounded fair game with a continuous limiting
balance, convergence in mean and an **empty divergence sublocale**.
These results are proved in Lean.

## A bet whose sign reverses

Start with balance $p=0$ and signed stake $d=1$. A negative stake means
betting on tails.

| Toss | New balance | Next stake |
|---|---|---|
| Heads | $p+d$ | $d/2$ |
| Tails | $p-d$ | $-d$ |

The two next balances average to the present balance. The size of the
next change is always $|d|$. A head halves that size. A tail preserves
it, reversing the direction of the bet.

For instance, after H the state is $(1,1/2)$. Further tails alternate
between $(1/2,-1/2)$ and $(1,1/2)$. A report of one head followed by
a million tails still permits a change of half a coin on the next toss.

**Why the balance stays bounded.** Set $c=2p-d$, twice the midpoint of
the two balances seen on successive tails. A tail leaves $c$ unchanged.
A head moves it by $5d/2$. In either case

$$
|c_{n+1}-c_n|+5|d_{n+1}|=5|d_n|.
$$

Sum from $n$ to $m-1$ and use $2p=c+d$ to obtain

$$
2|p_m-p_n|
\le 5(|d_n|-|d_m|)+|d_n|+|d_m|
\le 6|d_n|.
$$

In particular the balance stays between $-3$ and $3$. Its finite-prefix
price tables form a uniformly integrable martingale. They converge in
$L^1$ and are exactly the successive conditional prices of that limit.
See [the game and the estimate](../LocaleLean/Integration/ReversingStake.lean)
and [the averaging rule for two children](../LocaleLean/Integration/NoAlarmMartingale.lean).

## What a run of heads buys

A run of $k$ heads ending at time $N$ forces $|d_N|\le 2^{-k}$.
The absolute stake can only decrease. Hence **every pair** of balances
at times $m\ge n\ge N$ differs by at most $3\cdot2^{-k}$.
For $k=5$ this is $3/32<1/10$.

For fixed $k$ the reports “the run starts at position $j$” cover the
random coin locale as $j$ varies. This uses the [word recurrence
theorem](ALMOST_SURE_LAWS.md#every-word-arbitrarily-late). On the
$j$th open the deadline is $j+k$. This proves the Cauchy condition at
every requested accuracy. The criterion below gives a continuous limit
on these same original opens. It also gives error below any strictly
larger tolerance from the indicated deadline.

**Why a common patch fails.** Every nonempty original open contains an
entire prefix cylinder. The stake after that prefix has some fixed
positive magnitude $a$. Pick a tolerance less than $a$. For *each*
proposed deadline, extend the prefix by enough tails to get past the
deadline, then take one more toss. This finite extension has positive
mass. It witnesses a change of size $a$ inside the open.

The extension can be chosen separately for each deadline. Insisting
on an infinite string of tails would contradict word recurrence. This
explains how the argument coexists with empty divergence. See
[the proofs of both assertions](../LocaleLean/Integration/StakeDeadlines.lean).

## The local Cauchy criterion

Suppose the observations at each stage form a finite partition and the
martingale is bounded in $L^1$. The original base and the observer's
base are fitted σ-frames with finite valuations. The map on reports
preserves mass, and the observer's law is faithful. The observer may
be using the original reports.

Let $A_{k,N}$ be the open that witnesses two prices at times at least
$N$ differing by more than $1/(k+1)$. Transport this open to the
observer's space. Say that a patch passes test $k$ if for some $N$
it is disjoint from this transported open. The deadline may depend on
both the patch and $k$.

**Proved.** The following conditions are equivalent.

* For each $k$ a countable open cover passes test $k$.
* The almost sure limiting class has a continuous real version on the
  observer's space to which the original prices converge locally at
  each accuracy. The cover may depend on the accuracy.

On **each individual open** uniform convergence to that real is
equivalent to passing every test there. A single cover passing every
test therefore gives uniform convergence on the very same patches.
It also rules out the original divergence sublocale after pullback.

Here uniform error below $t$ on a patch means that after the deadline,
for every current cell, the part of the patch in that cell lies in a
rational interval for the real contained in the interval of radius $t$
around the current price. Everything is stated in terms of opens.

**How the forward implication works.** Use the Boolean hull as a
temporary space where the limit is already a real. There the
[almost uniform estimates](ALMOST_SURE_LAWS.md#a-deadline-can-give-a-continuous-real-for-free)
supply an auxiliary cover with uniform convergence. Suppose an original
patch rules out swings above $r$ from time $N$. For any $t>r$, compare
a price after $N$ with one sufficiently late price on each auxiliary
piece to get within $t$ of the real. The late time can vary between
pieces. The bound on the first price holds across their union.

For each inner rational interval strictly inside an outer interval,
use just one sufficiently fine accuracy. The corresponding patch-cell
reports meeting the inner interval lie inside the outer interval.
Taking their unions over the inner intervals recovers every test of
the limit in the observer's own reports. The reverse implication
compares two intervals containing the same real on a common later
cell. This needs no evaluation at a point.

See [the transfer of estimates](../LocaleLean/Integration/LocalSwings.lean),
[the recovery of the real](../LocaleLean/Integration/LimitDescent.lean)
and [both equivalences](../LocaleLean/Integration/CauchyCriterion.lean).

## How many extra answers are enough?

For the game, the distinction is between

$$
\begin{aligned}
&\forall k\ \exists\text{ cover }(W_i)\ \forall i\ \exists N
      && W_i\wedge A_{k,N}=\bot,\\
&\exists\text{ cover }(W_i)\ \forall k\ \forall i\ \exists N
      && W_i\wedge A_{k,N}=\bot.
\end{aligned}
$$

The first holds on the original space. The second fails on every
nonempty original open. What if we add extra answers specifically
chosen for this game?

### Finitely many bits still fail

Allow each new bit to be an arbitrary Boolean event in the measured
hull. The event can depend on the entire future. Neither answer needs
to have been open originally.

Start inside any nonempty old open. Fix the first bit to yes if its
yes side meets every nonempty old subreport there. Otherwise shrink
to a nonempty old subreport where the bit is forced to be no. Repeat
with the next bit restricted to the event of all answers chosen so far.
After finitely many steps the combined event $D$ meets every nonempty
old subreport of some nonempty old open $V$.

On $D$, every refined report agrees with some old report. One member
of any proposed cover meets $D$ inside $V$. Let $B$ be its old report
on $D$. Then $B\wedge V$ is nonempty and each old open excluded by
that cover member must miss $B\wedge V$. Otherwise the intersection
would meet $D$. All the swing exclusions of that member would
therefore hold on one nonempty old patch. The tails argument rules
this out.

This [finite-answer lemma](../LocaleLean/Integration/FiniteAnswers.lean)
applies to any list of old exclusions on a finite faithful fitted base.
It allows the new answers to depend on the process, in contrast to
the [problem of a universal observer](ALMOST_SURE_LAWS.md#revealing-the-limit-can-leave-dense-divergence).

### One integer suffices

Choose any $\varepsilon>0$. Use nested exceptional opens $E_i$ whose
masses sum to less than $\varepsilon$. Outside each $E_i$ there are
deadlines for every accuracy. Make their membership questions decidable
and return the index $K$ of the first negative answer. The tail reports
are exactly the transported $E_i$. Thus

$$
\mathbb E[K]=\sum_{i\ge0}\Pr(K>i)<\varepsilon .
$$

The clopens $\{K\le i\}$ cover and each has uniform convergence to a
continuous real. Every tail $\{K>i\}$ has **positive** probability. A
vanishing tail would make one old exceptional open empty by faithfulness,
giving a global deadline at each accuracy.

The small mean describes the value of the label. It gives no bound on
the time to recognize it or on the deadlines it selects. In particular
one cannot get this information just by waiting for a finite prefix.
See [the two theorems for this game](../LocaleLean/Integration/StakeInformation.lean)
and [the general construction](../LocaleLean/Integration/DeadlineIndex.lean).

### Is there a weakest way to obtain the deadlines?

[No.](CERTIFICATION.md) For every proposed extra test and every
positive budget, one integer below that mean budget gives a common
cover while leaving the test unobservable. Thus no solution is below
all the others. The [Lean proof](../LocaleLean/Integration/StakeRefinements.lean)
applies the general theorem for decreasing open violations to the
separate deadline covers and the absence of an old uniform patch.

[The stronger result](SOLUTION_ORDER.md) uses the size of the next
jump as a decidable alarm. Every countable family of successful observers
admits a single strictly weaker solution, again within any positive
mean-label budget. Prescribing a feasible eventual schedule instead
determines a canonical weakest observer for the jump questions.

## A single delayed bet

Choose any open alarm $U$ on the random fair-coin locale. Start at zero.
At the first stage when the current prefix cell is contained in $U$, bet
one unit on the **next** toss. Keep that balance forever. This defines
a fair martingale with possible balances $0,1,-1$. It converges in $L^1$.

Let $P_N$ be the clopen report that the bet has already paid by time $N$.
These reports cover $U$. A prefix certifying $U$ guarantees payment after
one further toss. Write $S_N(t)$ for the open that two balances at or
after $N$ differ by more than $t$. Lean proves

$$
S_N(1/2)=U\wedge P_N^c.
$$

An unpaid future bet changes the balance by one, and a paid bet can never
change it again. For every positive threshold the swing open is contained
in the same late-payment open. Thus the divergence sublocale is empty.
It would require that the bet pays and that it is unpaid at every stage.

For **any** change of reports $b$, the following are equivalent.

1. A cover gives local half-unit Cauchy deadlines.
2. A cover for each accuracy gives local Cauchy deadlines.
3. $b(U)$ has an open complement.

Indeed, on a patch with a half-unit deadline $N$, $P_N$ already decides
whether the alarm ever rings. Conversely, combine a certificate of silence
with the finite payment reports. The [original alarm](MARTINGALES.md)
has no open complement. It gives a bounded martingale with empty divergence
and no local deadline cover even for a single precision.

Consequently a family of price displays gives local Cauchy deadlines
for **all** bounded-by-one martingales with empty divergence exactly when
it gives full conditioning. Testing just the single-bet games suffices.
Every countable family misses one. The alarm can depend on that family.

The prefix test uses containment in the quotient, which need not be
computably decidable. See [DelayedBet](../LocaleLean/Integration/DelayedBet.lean),
especially `swings_half`, `local_iff`, `full_iff_bounded` and `countable_misses`.

## What this separates

| Example | What succeeds | What still fails |
|---|---|---|
| [The displayed bit](ALMOST_SURE_LAWS.md#revealing-the-limit-can-leave-dense-divergence) | A continuous limiting payoff and convergence in mean | A dense null divergence region survives |
| [A single delayed bet](#a-single-delayed-bet) | Divergence is empty and the game converges in mean | Even one requested tail bound can lack a cover |
| The reversing stake | A continuous limit and a cover for each precision | No nonempty patch works for all precisions |
| The same stake with the integer | One increasing clopen cover works for all precisions | Every finite cutoff on the label leaves a positive tail |

[The general one-jump theorem](MARTINGALE_OBSERVERS.md) extends
the delayed bet calculation to processes whose nonzero quotes stay
fixed and are bounded away from zero. On a faithful
finite fitted base with a generating filtration, promotion from
separate to common covers for all bounded martingales is equivalent
to local compactness. See also the [null obstruction](DEADLINE_OBSTRUCTION.md)
for the original reversing stake.
