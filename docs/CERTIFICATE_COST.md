# What is the cost of a sufficient label?

A task can be solved by one integer and still force every such
integer to have infinite mean. Another task can have solutions
of arbitrarily small mean without any minimal observer. Here is
a criterion that distinguishes the two.

Fix a faithful Boolean event algebra $B$ with finite law $\nu$ and
a hereditary task $P$. A sufficient label $a$ is a discrete map
whose event $[a=i]$ is good for every $i\in\mathbb N$. Write

$$
 r_k=\inf_{W_1,\ldots,W_k\in P}
        \nu\left(1\setminus\bigvee_{i=1}^kW_i\right),
 \qquad
 C=\inf_{a\ \mathrm{sufficient}}\sum_{i\ge0} i\,\nu[a=i].
$$

A label of zero costs zero. Read the integral as an expectation for
a probability law. The list regions can overlap. Good regions are
events in $B$, so arbitrary event disclosures are allowed. Only
the label may be used to justify the answer in this calculation.
An observer using other old reports after seeing the label can face
a different optimization problem.

## Optimal finite lists give a summability test

**Lean theorem.** With infinite values allowed,

$$
             \sum_{k\ge1}r_k\ \le\ C\ \le\ 4\sum_{k\ge1}r_k.
$$

In particular, a sufficient integer of finite mean exists exactly
when the series converges. No attainment or nesting of the best
finite lists is assumed.

For the lower bound use the first $k$ values of any proposed
integer. Its $k$th uncovered mass is $\nu[a\ge k]$. Summing
gives precisely the mean, by the tail-sum formula.

For the upper bound let $b_k$ be a summable decreasing bound on
attainable uncovered masses for lists of length $k$. Take lists
of lengths $1,2,4,\ldots$ and concatenate them. For any $m\ge0$,
let $p$ be the least power of two at least $\lfloor m/4\rfloor+1$.
The list of length $p$ has been completed after $2p-1\le m+1$
entries. Thus the mass outside the first $m+1$ entries is at most
$b_{\lfloor m/4\rfloor+1}$. A positive remainder after all entries
would contradict summability and faithfulness.

Disjointize by first occurrence. All cells are still good and no
prefix union has changed. Each bound $b_k$ contributes at most
four times to the mean. Take $b_k$ to be $r_k$ plus a positive
decreasing geometric error of arbitrarily small sum. This proves
the upper bound for the infimum. The constant here is a guarantee
for this construction. Sharpness is open in this development.

## Small cost versus attainment

* $C=0$ iff a single good event can leave arbitrarily small mass
  uncovered. This follows from the bounds and monotonicity of
  $r_k$. Equivalently, sufficient labels exist under every
  positive mean budget.
* A sufficient label **attains** zero iff $1\in P$. A zero mean
  makes the event $[a>0]$ null and therefore zero in $B$.
* If $P$ is closed under finite unions and good events cover the
  top, $C=0$. Finite initial unions of a good cover approach
  full mass. This explains the cost phenomenon for deadlines,
  where two good regions can use the larger deadline at each
  accuracy. [The order of solutions](SOLUTION_ORDER.md) gives
  much more control over which reports those labels require.

The proofs are in [CertificateCost](../LocaleLean/Integration/CertificateCost.lean),
`EventTask.profile_le_best`, `label_of_lists`, `best_le_four_profile`,
`finite_mean_iff`, `cheap_iff`, `attained_zero_iff` and `cheap_of_union`.

## When the lower bound is attained

Suppose there is a [coarsest sufficient partition](ANSWER_TABLES.md#coarsest-descriptions-and-the-connection-to-decision-memory).
That is, each good region lies in a single cell, and each cell
is good. Arrange its nonzero cells by decreasing mass. Each step
can take a largest unused cell, since a summable list of masses
tends to zero. No cell of positive mass can be passed over
indefinitely. If the list ends, pad it with empty cells.

Any $k$ good events lie in at most $k$ cells, hence cover at most
the total mass of the first $k$ cells. So the arranged label
attains **every** $r_k$ and $C=\sum_{k\ge1}r_k$. This covers in
particular the case of feasible unambiguous answers. See
[OptimalCertificate](../LocaleLean/Integration/OptimalCertificate.lean),
`Coarsest.prefix`, `Coarsest.arrange` and `Glues.optimal`.

For a concrete example take the task of identifying $N$ with

$$
   \Pr(N=n)=\frac{1}{(n+1)(n+2)}.
$$

The probabilities telescope and are decreasing. The coarsest
cells are singletons. The optimal uncovered mass is
$r_k=1/(k+1)$. The harmonic series diverges, so **every**
sufficient integer has infinite mean. The task still has a
coarsest encoding and a least observer. One bounded price
$1/(N+1)$ generates exactly the same information as $N$.
See [InfiniteCertificate](../LocaleLean/Integration/InfiniteCertificate.lean),
`Atomic.Harmonic.infinite`, and [LabelPrice](../LocaleLean/Integration/LabelPrice.lean),
`label_price`.

This cost is the expected zero-based index. It does not charge
for precision of a real readout or the operations needed to
recognize a cell. On a finite set the first-success formulation
is the weighted minimum-sum set cover objective with the
usual one-based positions shifted down by one. For exact
answers the order by decreasing mass is the classical optimal
guessing order. The comparisons here are mathematical
identifications. No claim of a new approximation factor or
a literature priority is made.

## Using old reports to decode

A different problem is to encode the **observer** generated by a
label, leaving all old reports available. For a fitted base with
faithful Boolean hull $B$ and old report map $J$, fix a report
family $S$ above $JX$. Call $D$ a chart when every report of $S$
restricted to $D$ is the restriction of an old report. The choice of
old report may depend on both $D$ and the report being read.

[LabelCharts](../LocaleLean/Integration/LabelCharts.lean) gives two
exact criteria.

* An integer generates $S$ over the base iff countably many charts
  that are clopen in $S$ cover the top.
* Integers of arbitrarily small mean generate $S$ over the base iff
  for every $\epsilon>0$ there is one chart clopen in $S$ with
  complement of mass less than $\epsilon$.

Indeed the cells of a generator are clopen charts. Conversely enumerate
a clopen chart cover and stop at the first success. Each resulting cell
inherits the chart property, so the original opens together with the
index recover every report by gluing. For the second criterion look
at the zero cell of a cheap generator. Conversely choose charts with
failure probabilities below $\epsilon 2^{-n-2}$. The tail after trial
$n$ has mass at most the failure probability of that trial. Summing
the tails proves the claim. This calculation requires no independence.

When the old opens are countable joins of clopens, **every integer
observer has arbitrarily cheap integer generators**. First predict
each of finitely many leading cells by old clopens, to any desired
accuracy. The region where the label is in this finite list and all
the predictions agree is a clopen chart of the new observer. The
prediction errors and the tail can have arbitrarily small total mass.
One obtains the second criterion. See `label_generated_iff`,
`cheap_generator_iff`, `large_label_charts` and `recode`. The old
basis hypothesis follows for instance from regularity with a faithful
finite law by [measured interpolation](PRICE_SOLUTIONS.md#prices-and-decisions-generate-the-same-observers).
For a regular base with null differences the same recoding works
by using a clopen presentation of the old image. See
[RegularReports](../LocaleLean/Integration/RegularReports.lean),
`regular_image` and `recode_regular`.

For a single bit one can report just its disagreement with an old
prediction. The disagreement can be arbitrarily rare and the bit is
recovered exactly using that prediction. Thus even the entire family
of minimal solutions of certain [binary tables](BINARY_OBSERVERS.md)
can be realized under every positive budget. See
[RareDecision](../LocaleLean/Integration/RareDecision.lean),
`predict_bit`, `rare_decision` and `cheap_minima`.

**Example on paper.** Give $\mathbb N$ the topology of a convergent
sequence with limit $0$ and the harmonic law above. The points $n>0$
are isolated. By looking at old clopen sets one can recognize every
finite list of these points. The exact identity task still forces
infinite mean for every label used alone. The full observer is now
obtainable with arbitrarily small mean when old reports are available.
Give label zero to a long initial segment, and group the remaining
isolated points under label one. Within the zero cell the old topology
separates the finitely many points, and within the one cell each
singleton was already open. The cost is just the tail probability.
No constant label gives the full observer since the limit is not
isolated. The two-letter encoding shows both the importance of the
decoder's old information and the difference between an infimum and
a minimum.
