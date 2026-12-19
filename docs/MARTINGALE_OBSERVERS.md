# Which information gives a martingale deadline?

There are two ways to change the problem. We can supply more reports
about the **same** sequence of prices. We can also keep the opens and
the law fixed, change which reports can be read at finite times and
**reprice the same payoff**. These operations have different answers
to the least-refinement question. The results below are checked in
Lean. See [the survey](OBSERVERS.md) for the wider programme.

## Empty divergence can miss even one accuracy

On the random fair-coin locale choose any open $U$. Start at zero.
At the first prefix whose entire cell is in $U$, bet one unit on the
next fresh toss. Keep the resulting $+1$ or $-1$ forever. Conditional
averaging gives zero before the bet. The nonzero prices appear on
increasing clopens $C_n$ with join $U$, because every open is covered
by prefix cells. This is a uniformly integrable martingale converging
in mean.

The key calculation works for any [one-jump process](../LocaleLean/Integration/OneJump.lean)
whose nonzero quotes are frozen on descendants and have magnitude
at least $\delta>0$. With $U$ the eventual nonzero open, for
$0\le t<\delta$ the open witnessing a swing larger than $t$ after
time $N$ is exactly $U\wedge C_N^c$. The intersection of the associated
open sublocales is empty. Yet a deadline cover after an observation map
$b$ exists **iff $bU$ has an open complement**. On a patch with a
deadline the price is either already nonzero or will never be nonzero.
The latter pieces assemble into the missing complement. Conversely
the complement and the $C_n$ give a cover of exact stabilization.

* [`AlarmBet.empty_without_deadlines`](../LocaleLean/Integration/AlarmBet.lean)
  takes the old dense alarm of probability at most one half. It has
  no complement, so even tolerance $1/2$ fails. `rare_failure` proves
  this for some arbitrarily rare alarm after any preselected countable
  collection of price requests.
* [`OneJump.least` and `AlarmBet.least`](../LocaleLean/Integration/MartingaleObserver.lean)
  identify the least fitted observer for one bet. It simply decides
  $U$. The first time of payment need never be requested as a new label.
* Within continuous price refinements on random coins, passing **all**
  these tests at $1/2$ is equivalent to full conditioning. This also
  suffices for a common cover for each L¹-bounded martingale on any
  filtration. The cover may depend on the process. Even in a measured
  extension, any positive report fails for some arbitrarily rare
  one-jump bet. See `full_iff_alarm`, `full_iff_bounded_empty`,
  `full_iff_martingales` and `no_universal_patch`.

## One martingale tests promotion

Fix a faithful finite valuation on a fitted σ-frame $X$ and a
generating sequence $F$ of finite positive partitions. Each open is
a countable join of tests decided at finite times. Write $F_n x$ for
the conditional price of $x\in L^1$ at stage $n$.

1. For a uniformly integrable martingale, separate local deadlines
   for all accuracies are equivalent to continuity of its limiting
   class on $X$. Indeed an interval containing a payoff on a whole
   cell contains all later averages there. Refine the inverse images
   of short intervals by finite reports. The reverse direction uses
   the existing descent theorem. Thus separate certification for
   $F_n x$ is independent of the generating sequence. See
   [`Martingale.local_iff_continuous`](../LocaleLean/Integration/ContinuousLimit.lean).
2. For a continuous representative $f$ of $x$, one cover works for
   every accuracy iff $X$ is covered by finite-time reports on which
   $f$ is uniformly continuous for the partitions. This means that
   at every tolerance some single stage confines each relative cell
   to a sufficiently short interval. Equivalently $f$ is bounded on
   the patch and every pair of separated rational cuts can be
   distinguished there at a finite stage. See
   [`Generates.common_iff`](../LocaleLean/Integration/UniformPrice.lean)
   and [`uniformOn_iff`](../LocaleLean/Integration/FiniteSeparation.lean).
3. [`Generates.compactness_test`](../LocaleLean/Integration/CompactnessTest.lean)
   constructs **one continuous payoff in $[0,1]$** depending on $F$.
   On every finite-time report $V$ its prices converge uniformly iff
   $V\ll 1$. Hence local compactness is equivalent to promotion from
   separate to common deadlines for all $[0,1]$-valued martingales.
   It is also equivalent to [promotion of all increasing covers](IDEAL_PROMOTION.md).

The construction uses [a binary test for compactness](../LocaleLean/Integration/CompactDecisions.lean).
On a patch $V\ll1$, a finite stage suffices for each clopen decision.
If $V\not\ll1$, refine a cover with no finite bound on $V$ by finite
tests and take first successes. Infinitely many answer cells meet
$V$. Relabel them so every integer occurs there. A subset of the
integers can now disagree with the $n$th finite test on the $n$th
cell, for every $n$. This gives one bad clopen per unsuitable finite
report. There are only countably many such reports. Store the bad
clopens as ternary digits 0 and 2. The gaps between prefixes make
uniform approximation equivalent to finite decision of each digit
on the patch, with a separate time for each digit. See
[`Digits.encode`](../LocaleLean/Integration/UniformDigits.lean).

## Changing the finite observations

* [Finite tests](../LocaleLean/Integration/FiniteTests.lean) order
  filtrations by inclusion of their finite-time test algebras.
  Each source stage can be recovered after a finite delay.
  [`adjoin_le_iff`](../LocaleLean/Integration/FiniteAcquisition.lean)
  gives the least extension for a prescribed countable list of
  clopen decisions. On a faithful finite observer a generating
  filtration exists iff it is regular and countably based.
* [`Generates.adapt_iff`](../LocaleLean/Integration/AdaptedPrices.lean)
  considers countably many continuously represented payoffs. Some
  finer filtration supplies a joint cover for their repriced processes
  iff a single old cover bounds each payoff on each patch. Bounds may
  depend on both indices. For bounded payoffs convergence can even be
  made global. The construction adjoins one intermediate clopen for
  each rational pair of cuts. For one payoff continuity suffices.
* [`Generates.cheap_iff_locallyCompact`](../LocaleLean/Integration/IntegerPayoffs.lean)
  shows that testing this joint property on sequences of old integer
  payoffs with **total** expected value below any prescribed positive
  budget already characterizes local compactness. The layer integral
  of the displayed integer equals its label mean. Grouping waiting
  times preserves the patches with a finite bound.
* [`locallySubordinate_iff`](../LocaleLean/Integration/LocalFiltration.lean)
  characterizes preservation of all common price covers. There must
  be one target cover on each member of which every source finite
  test agrees with a target finite test. One bounded continuous
  payoff per source tests this whole comparison.
* [`no_minimal_common` and `descending`](../LocaleLean/Integration/WeakerFiltrations.lean)
  show that if a common cover originally fails, there is no minimal
  solving extension in the finite-test order. Given any new finite
  decision, exhaust the space by old finite reports on each of which
  it was already finitely decidable. Retain new tests only where they
  agree with old ones outside some stage of this exhaustion. This
  loses the specified decision while preserving every local comparison.
  Iteration yields a descending sequence with only the original tests
  in common.

In particular the [reversing stake](LOCAL_CONVERGENCE.md) gives two
different acquisition problems. Repricing its continuous limit can
restore a common cover without changing the opens. Keeping its
original quotes leads to the [order of solving observers](SOLUTION_ORDER.md)
and a [nonempty null obstruction](DEADLINE_OBSTRUCTION.md).
The two orders should be kept separate in any operational cost model.
