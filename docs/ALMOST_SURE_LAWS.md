# What can “almost surely” become?

A coin is tossed forever. Wait until the word HHTHT appears, starting
anywhere after the millionth toss. On the random coin locale there is a
**total natural-number-valued answer** to this question. Its parity,
membership in a chosen set of waiting times and the exact first success
are all decidable there. Any proposed finite time limit still misses a
positive-probability report.

Now try “tell me when the empirical average will stay within one percent
forever.” Finding a finite word has a positive witness. Ruling out every
future violation asks for different information. This distinction predicts
when the locale improves an almost sure law directly and when an extra
observation can help. The [worked strong law example](COIN_FREQUENCIES.md)
checks both answers for the very same sequence of empirical averages.

## Five conclusions worth separating

| Conclusion | Precise test | What a successful proof supplies |
|---|---|---|
| A failure is null | $\mu^*(D)=0$ | Arbitrarily cheap open insurance against it |
| Persistent failure is empty here | $D=\bot$ | Inconsistency of imposing all of the failure conditions |
| Local deadlines at each accuracy | A cover for each requirement, with a deadline on each piece | A certificate for the precision requested |
| One cover for all accuracies | A single cover, with a deadline for each piece and requirement | A report sufficient even when precision is chosen later |
| Global deadlines | One bound on $\top$ for each requirement | Uniform control without consulting any further report |

For countably many decreasing open tails on the original space, each
line implies the lines above it. The [reversing stake](LOCAL_CONVERGENCE.md)
separates the two kinds of local deadlines. A change of reports must
be named explicitly.

## Positive witnesses already work on Ran

**Proved.** Let $\mu$ be a finite valuation on a fitted σ-frame, and let
$\pi$ denote the map on opens to its random quotient. For opens $U,V$,

$$
\begin{aligned}
\pi U \le \pi V
&\iff \mu(U)=\mu(U\wedge V)\\
&\iff \mu^*(\operatorname{open}(U)\wedge\operatorname{closed}(V))=0\\
&\iff \pi^*(\operatorname{open}(U)\wedge\operatorname{closed}(V))=\bot .
\end{aligned}
$$

In particular an almost sure obligation to produce one of a countable
family of witnesses $V_i$ whenever $U$ holds becomes an exact cover

$$
\pi U\le \bigvee_i\pi V_i.
$$

One may impose a family of these implications all at once. Each holds
on the same Ran. This does not require taking an infinite intersection
in the original frame of opens.

If $U_i$ are countably many open answers whose union has full mass and
whose pairwise intersections are null, their images form an exact
partition. A set $S\subseteq\mathbb N$ of answers is tested by
$\bigvee_{i\in S}\pi U_i$, with open complement supplied by the other
answers. These inverse images give a σ-frame homomorphism from the
powerset of the naturals. This is a map from the random locale to
discrete $\mathbb N$. See [the open laws and search API](../LocaleLean/Integration/ExactLaws.lean).

### Every word, arbitrarily late

**Proved for the fair coin.** Let $W(n,w)$ be the clopen test for word
$w$ at position $n$, with positions numbered from zero. For each $N$,

$$
\bigvee_{i\geq 0} W(N+i,w)=\top .
$$

Suppose otherwise. The closed failure would have positive mass by
faithfulness. The [high-quote lemma](../LocaleLean/Integration/HighQuotes.lean)
would give a prefix of length $n\ge N$ on which failure has conditional
probability greater than $1-2^{-|w|}$. But appending $w$ to that very
prefix guarantees success and retains fraction $2^{-|w|}$ of its mass.

The high-quote lemma uses only a generating sequence of finite observations.
If all late quotes were at most $t<1$, the same bound on the conditional
average would extend to every open by generation. A positive sublocale
has a covering open arbitrarily close to its own mass, contradicting that
bound. The calculation uses the [signed ticket](CHANGE_OF_LAW.md) of the
sublocale.

The first successful offset gives the promised map. For a nonempty
word, repeating the opposite of its first bit defeats any proposed
finite deadline on an entire positive cylinder.
[The construction](../LocaleLean/Integration/RecurringWords.lean)
does not select an infinite random sequence. A global element of the
random coin locale is unavailable, even though the waiting time is a
perfectly good map out of it.

The [first disagreement of two coins](JOINT_RANDOMNESS.md#a-total-waiting-time)
has mean waiting time two. On the product of two individually random
locales they can agree forever. Passing to the random locale for the
independent pair makes disagreement a total search. Its parity becomes
clopen, with prices alternating between $1/3$ and $2/3$ as we condition
on longer matching prefixes.

There is a converse use for these exact searches. If every clopen
price along a sequence of laws converges, it converges for *every*
predicate on the first successful test in a countable clopen cover.
This forces the limiting deadline probabilities to approach one. On a
clopen-generated base, [the limits automatically give a law](COUNTABLE_TESTS.md#why-convergence-on-all-clopens-forces-a-law).

## Persistent violations

For requirement $k$ and stage $N$, let $A_{k,N}$ be the open asserting
that a violation can be witnessed at some stage at or after $N$. Assume
$A_{k,N}$ decreases with $N$. For instance a pair of sufficiently far
apart quotes can witness a Cauchy violation. Put

$$
D=\bigvee_k\bigwedge_N\operatorname{open}(A_{k,N}).
$$

**Proved.** On a fitted base with a finite valuation the following
statements are equivalent.

1. $\mu^*(D)=0$.
2. For every $\varepsilon>0$ one old open $U$ of mass below $\varepsilon$
   works for **all** requirements. For each $k$ there is $N$ with
   $A_{k,N}\le U$.
3. One $[0,1]$-valued lower payoff, displayed as a continuous real price,
   gives increasing clopens $V_i$ covering the refined space. On each
   $V_i$ and for each $k$ there is $N(i,k)$ with
   $b(A_{k,N(i,k)})\wedge V_i=\bot$. Each $V_i$ is the complement of
   a transported old open costing less than $1/(i+1)$.

Here $b$ is the map on opens to this particular price refinement.
Continuity of outer mass from above gives small tails for one requirement.
A summable budget combines them. Intersecting two good exceptional opens
preserves the estimate by taking the larger deadline. This is exactly
what is needed for the [bounded staircase](PROBABILITY_ZERO.md). The
converse uses an open cover to rule out the old failure after pullback,
then preservation of outer mass. See
[the general theorem](../LocaleLean/Integration/TailLaws.lean).

The order of quantifiers in 3 matters. The patch is common to every
requirement, the deadline may depend on both indices, and choosing
another law may require another display. The existence proof gives
no algorithm for querying a price or computing the deadlines.

### One integer can select deadlines for all accuracies

**Proved.** We may decide a nested sequence of old exceptional opens
instead. The resulting [discrete report](PROBABILITY_ZERO.md#rarely-needing-a-large-answer)
$K$ has arbitrarily small mean. For every $i$, the clopen $\{K\le i\}$
has deadlines for all the requirements at once. These clopens cover.
The output $i$ indexes a row of deadlines. Those deadlines themselves
may be very large. On a faithful base, deciding finitely many old opens
preserves every nonempty exception, so the distinction between a finite
and an unbounded range matters. See
[the theorem](../LocaleLean/Integration/DeadlineIndex.lean).

### Borel–Cantelli with a local last occurrence

**Proved.** For opens $E_n$ with $\sum_n\mu(E_n)<\infty$, put
$A_N=\bigvee_{n\ge N}E_n$. The sublocale of infinitely many occurrences
has outer mass zero. This direction needs neither independence nor
fittedness nor finite total mass. Under the finite fitted hypotheses,
one bounded price gives a clopen cover on whose $i$th piece all
occurrences from some $N_i$ onward are impossible. The deadline is an
upper bound. It need not identify a final occurrence, and there may
have been no occurrences at all.
[Proof and change-of-law application](../LocaleLean/Integration/BorelCantelli.lean).

### The strong law of large numbers

**Proved for i.i.d. coins.** Starting after any time $N$, seeing a
frequency within $r>0$ of the bias is a full open. On Ran it is an
actual cover. For fair tosses the persistent failure to stay within
$1/4$ of $1/2$ is dense, nonempty and null. Indeed the same dense part
sees arbitrarily late visits to every interior bias at every precision.
One bounded price gives patches with deadlines for **all** real
tolerances and removes the persistent exception.

See [the three statements side by side](COIN_FREQUENCIES.md) and
[their formal proofs](../LocaleLean/Integration/RandomFrequency.lean).
The input estimate uses mathlib's classical strong law. The separation
of conclusions takes place in the locale.

### Countably many martingales on one cover

**Proved.** Take countably many $L^1$-bounded martingales $s^j$ on the
same finite fitted base. Their filtrations and bounds $B_j$ may differ.
There are signed classes $x_j$ with $\|x_j\|_1\le B_j$, each fixed by
projection onto its filtration, and **one** bounded price with a common
increasing clopen cover. On patch $V_i$, for process $j$ and tolerance
$t>0$, there is a deadline $N$ such that whenever $m\ge n\ge N$ and
the time-$m$ cell $C$ meets the patch after transport,

$$
\left|\operatorname{quote}_C(s^j_n)-\operatorname{quote}_C(x_j)\right|<t.
$$

These are the original finite-cell quotes. The same display makes every
old divergence sublocale in the list empty. The proof combines the
[almost uniform estimates](MARTINGALES.md) and checks actual oscillation
on each patch. See [the common-cover theorem](../LocaleLean/Integration/ExactConvergence.lean).

### A deadline can give a continuous real for free

**Proved.** There is a stronger conclusion for the later-cell estimates
above. On **any** fitted, faithful, mass-preserving refinement with such
estimates on a cover, each limit has a continuous real version $F_j$.
After the local deadline, the entire part of the patch in the current
cell lies in a rational interval for $F_j$ contained in

$$
(\text{current quote}-t,\ \text{current quote}+t).
$$

Thus one gets actual local uniform convergence to the real. The same
staircase of exceptional opens suffices. There is no need to encode the
answers in it.

The proof has two parts.

1. First work where a continuous version exists. Use the price tables
   of $x_j$ as auxiliary approximations. They converge to $x_j$ in
   $L^1$ because the filtration projection fixes it. The later-cell
   estimates bound their averages on every refined subreport of the
   patch inside a current cell. Pass to the limit. A strict cut of the
   real violating those bounds would provide a nonempty subreport with
   the wrong average. Faithfulness excludes this.
2. To recover the real on the proposed refinement, temporarily work
   in its Boolean hull. For rational intervals $(r,s)$ strictly inside
   $(p,q)$, take the deadline at a tolerance much smaller than both
   margins. Every patch-cell meeting the inner interval has its whole
   real range inside the outer interval. The union of those patch-cells
   is a report of the proposed refinement. Taking all rational inner
   intervals recovers the inverse image of $(p,q)$ exactly. So every real
   test was already available on that refinement.

The proof uses [transport of signed classes](../LocaleLean/Integration/SignedTransport.lean),
[interval bounds from averages](../LocaleLean/Integration/RayBounds.lean),
[local estimates](../LocaleLean/Integration/RealDeadlines.lean) and
[descent of the limiting real](../LocaleLean/Integration/LimitDescent.lean).
The original martingale may fail to converge in mean. Only the auxiliary
tables use mean convergence.

### Do bounds on swings alone suffice?

**Yes.** For an $L^1$-bounded martingale on a finite fitted base,
take any mass-preserving map on opens to a finite faithful fitted
observer. If the observer can rule out late swings locally at each
accuracy, the prices converge locally at each accuracy to a continuous
real on that observer's space. The converse holds. One open gives
uniform convergence precisely when it gives swing bounds at all
accuracies. See [the criterion](../LocaleLean/Integration/CauchyCriterion.lean).

In the [reversing-stake game](LOCAL_CONVERGENCE.md), five consecutive
heads certify that every later pair of balances differs by at most
$3/32$. Every accuracy has such a cover. No nonempty original open
works for all accuracies. Even a finite list of arbitrary Boolean
answers cannot give a common cover, while one integer with arbitrarily
small mean does.

### A single display can include other prices too

**Proved.** We can require a continuous real version of every limiting
class on that same refinement. More generally take any countable list
of signed classes, even with no relationship between them. Choose a
pair of integrable lower accounts for each. Enumerate all their rational
strict cuts, together with any countable list of other opens we want
to decide, as $U_0,U_1,\ldots$. Display the bounded price

$$
T=\sum_{n\ge0}\frac{2}{3^{n+1}}\,\mathbf 1_{U_n}.
$$

If the first bit is zero the value is at most $1/3$. If it is two
the value is at least $2/3$. The gap makes the first bit decidable.
On either clopen side shift the cuts by the known payment to get the
tail. The same argument at smaller scale gives every subsequent bit.
Making the original cuts decidable gives continuous versions of the two
accounts, hence of their difference. Include the exceptional opens from
the common-cover proof to get the deadlines too.
[Digit argument](../LocaleLean/Integration/TernaryPrice.lean) and
[simultaneous versions](../LocaleLean/Integration/CommonDisplay.lean).

A single bounded price can therefore provide at least the information
in any prescribed countable price family. This is an existence statement.
The refinement may provide additional decisions, and reading later digits
requires finer precision.

Neither convergence in $L^1$ nor a uniform deadline follows from the
martingale bound alone. The existing
[double-or-nothing example](../LocaleLean/Integration/DoubleOrNothing.lean)
retains expected wealth one with almost sure limit zero.

## Empty failure can still leave no local deadline

Let $C_n$ say an alarm has rung by stage $n$. These clopens increase to
the open $U$ saying it ever rings. The late-alarm opens are
$A_n=U\wedge C_n^c$. It is inconsistent to insist the alarm rings and
that it has yet to ring at every finite stage. Indeed

$$
\bigwedge_n\operatorname{open}(A_n)=\bot .
$$

**Proved.** After *any* change of reports $b$, a cover with local
deadlines for these $A_n$ exists iff $b(U)$ has an open complement.
On a patch with deadline $n$, one only needs the test $C_n$ to decide
the final answer. Conversely, the finite ringing reports together with
the quiet open give a cover. Use the [original alarm](MARTINGALES.md)
to see the gap between empty failure and local deadlines.

On a clopen-generated finite fitted base, providing local deadlines for
**every** decreasing sequence of opens with empty intersection as
sublocales is already equivalent to reaching full conditioning. Every
old open can play the role of the alarm. On the random coin locale every
preselected countable price family therefore misses a deadline for
some such law. See [the characterization](../LocaleLean/Integration/LocalDeadlines.lean).

The same obstruction occurs for [a single fair bet](LOCAL_CONVERGENCE.md#a-single-delayed-bet)
on the toss after the first alarm. This bounded martingale changes
at most once. Its divergence is empty, and its half-unit swing reports
are exactly the late-payment reports.

## Revealing the limit can leave dense divergence

**Proved on the random fair-coin locale.** Give an observer any countable
collection of signed price displays. There is a yes-or-no payoff whose
finite-prefix prices $M_n$ satisfy all of the following.

* $0\le M_n\le1$ and the martingale converges in $L^1$ to the payoff.
* Inside every nonempty report and after every proposed time, one can
  still find a prefix with price arbitrarily close to one and a longer
  compatible prefix with price arbitrarily close to zero.
* Even **after also displaying the payoff itself** as a decidable bit,
  every tail of swings of size greater than $t$ is dense for every
  $0<t<1$. The original divergence sublocale pulls back to a dense,
  nonempty sublocale of outer mass zero.

Here the evolving prices are always the quotes of the **original**
finite-prefix observer. A person already shown the answer would use
different prices. The question is what that extra information certifies
about the behavior of the original quotes.

### How the payoff is chosen

Enumerate a countable basis of the given observer's reports, visiting
each twice. Start with the whole space and keep shrinking a dense open
region. At each visit take a new dense alarm cheap enough to leave
positive mass in the current report outside the alarm. Intersect the
remaining region with the alarm. In the Boolean event algebra the
successive differences are disjoint. Give alternate differences to the
two answers. Every nonempty report is split by the resulting bit.
[Construction](../LocaleLean/Integration/SplitEvent.lean).

In any report, the high-quote lemma applied to the yes part gives a
late prefix on which yes is very likely. Intersect that prefix with the
report. The no part is still positive, so now apply the same lemma to
get a later reversal. Each open asserting such a swing is dense. The
smallest dense sublocale is common to these opens, so the intersection
really is dense. The martingale convergence theorem gives nullity.
[Proof](../LocaleLean/Integration/Polarization.lean).

On either side of the displayed bit, every new report agrees with an
old one restricted to that side. Intersect the old report with the old
dense swing open **first**. The bit splits what remains, so even on the
specified side the swing is possible. This proves persistence on the
refinement that displays the answer.
[Report lemma](../LocaleLean/Integration/IndicatorReports.lean) and
[displayed limit](../LocaleLean/Integration/DisplayedLimit.lean).

Thus the answer can be continuously available while the convergence
has no local deadline on any nonempty report. A *different* display,
chosen using the exceptional opens, supplies both. No single countable
family does this for all martingales.

## How precisely can a law fail?

On a clopen-generated space of finite mass the possible infinitely-often
regions for summably cheap clopen errors are exactly the null
$G_\delta$ sublocales. A countable family of error types gives precisely
the countable joins of those regions. One can prescribe an arbitrarily
small positive budget for each type.

The smallest dense part of the random fair-coin locale lies in every
dense divergence region above. It contains no nonempty $G_\delta$
sublocale. Hence **no** sequence of finite observation tables can have
exactly this part as its divergence region, even without any probabilistic
assumptions on the tables. See [isolating an exception](EXACT_EXCEPTIONS.md)
and [the Lean criteria](../LocaleLean/Integration/ExceptionClasses.lean).

## What to try next

* Extend the frequency example to block statistics and to time averages
  in a stationary process. Separate recurrence of a finite witness,
  a local deadline and identification of the limiting value.
* [A single delayed bet](LOCAL_CONVERGENCE.md#a-single-delayed-bet)
  needs exactly the decision of its alarm.
* [One-jump martingales](MARTINGALE_OBSERVERS.md) show that empty
  divergence can miss a deadline even for bounded bets on random
  coins. Which null regions are exact divergence sublocales?
* Look for effective versions of the countable budget argument given
  rates of decay, rational error bounds and explicit finite observations.
  Track what needs choice in the current proof.
* Study conditioning in stages and limiting posterior odds under
  mutually singular priors. [The research plan](RESEARCH_DIRECTIONS.md)
  gives concrete examples.
