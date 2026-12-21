# The common obstruction to deadlines

For the [reversing-stake martingale](LOCAL_CONVERGENCE.md) the following
three statements hold together.

1. The divergence sublocale is empty.
2. There is a **nonempty null sublocale** that every acquisition
   supplying common deadlines must remove.
3. Every nonempty sublocale of that obstruction needs at least
   $\mathfrak d$ many $G_\delta$ factors to describe it by intersection.
   The obstruction itself requires exactly $\mathfrak d$.

Here $\mathfrak d$ is the least size of a family in $\mathbb N^\mathbb N$
which eventually dominates every sequence of naturals. There is no
assumption on the size of the continuum. One also needs $\mathfrak d$
successful observers to tell which removals are forced by the task.
This remains true with any prescribed positive budget for the mean
of a sufficient integer.

The Lean statements in [StakeObstruction](../LocaleLean/Integration/StakeObstruction.lean)
include `deadline_separation`, `every_piece`, `obstruction_size`,
`fitted_tests_size` and `cheap_tests_size`. The general results below
explain why the example works. These are classical results checked
in this development. Historical priority is open.

## Interchanging the schedule and the accuracy

Work over a fitted σ-frame $X$ with a finite law. Write $J:X\to B$
for its Boolean presentation, $R$ for its random sublocale, and
$O(U)$ for the open sublocale of $U\in X$. Let $A_{k,n}$ be an old
open indicating a possible violation for question $k$ at or after
stage $n$. Suppose $A_{k,n}$ decreases with $n$. On a good event
$D$, some complete schedule $f$ works, meaning

$$
  \forall k,\quad D\wedge J A_{k,f(k)}=0 .
$$

For a fixed schedule the largest such event is old closed. Write
$V_f=\bigvee_k A_{k,f(k)}$. Compare two sublocales inside $R$.

$$
\begin{aligned}
  \text{persistent failure} &=
    R\wedge\bigvee_k\bigwedge_n O(A_{k,n}),\\
  \text{common obstruction } Z &=
    R\wedge\bigwedge_{f:\mathbb N\to\mathbb N} O(V_f).
\end{aligned}
$$

The first lies in the second. Every schedule must choose a stage for
every question. The expression for the second follows from
[`deadline_formula`](../LocaleLean/Integration/ClosedAnswers.lean).
Every good event lies in $(JV_f)^c$ for some $f$. Thus $Z$ is the
global [priority obstruction](PRIORITY_OBSTRUCTIONS.md) of the
common task. This calculation uses the **sublocale lattice**.
Computing in $B$ alone loses the distinction in the example, since
both project to zero.

Three different conclusions can now be tested.

* The old observer supplies common deadlines iff old good reports
  cover. This is the strongest of these three tests.
* $Z=0$ iff every nonzero event contains a nonempty relatively
  old-open part on which a complete schedule works.
* $\mu^*(Z)=0$ iff some refinement supplies common deadlines.
  This follows from the full-information criterion, or by building
  a sufficient countable label from a countable good cover.

If old deadlines are available separately at every accuracy, then
the first sublocale is empty. Indeed each row has a cover disjoint
from its persistent violation. Solvability after acquisition follows
by choosing stages leaving a summably small mass in successive rows.
Neither observation proves $Z=0$. Conversely, even $Z=0$ only tests
priority resolution. A priority argument may use the failure of
earlier open tests to choose its answer.

## The largest forced removal

Let $P$ be any nonempty hereditary task in the event algebra with
**cofinal old closed answers**. This means that each $D\in P$ lies
inside some $F\in P$ with $F=(JU)^c$. This section needs neither a
countable basis nor increasing menus. Write $Z=Z_P(1)$.

For each good $D$ the neighbourhood $O(U)$ above contains $Z$ and
$JU$ misses $D$. Hence the priority closure of $P$ is the lower
endpoint $A_Z=\{D\mid C_D\wedge Z=0\}$ of its obstruction interval.
For a feasible $P$, the [removal theorem](LOCAL_ACQUISITION.md)
then gives

$$
 \text{every fitted solution removes }Y
 \quad\Longleftrightarrow\quad Y\wedge R\le Z.
$$

The same equivalence holds using just solutions by one sufficient
integer. An integer is sufficient here if each of its cells by
itself supports the whole task. The distinction between a chart on
which old reports can be used and a cell that already certifies
everything matters for [cost](CERTIFICATE_COST.md). See
[`ClosedAnswers.resolved`, `forced_removal` and `forced_labels`](../LocaleLean/Integration/ClosedAnswers.lean).

## Which observers can have a prescribed largest removal?

Say an observer removes $G$ **exactly** if its removed sublocales
are precisely all $Y\le G$. A removal by a fitted observer can be
enlarged to a $G_\delta$ removed by that same observer. This follows
from countable support of the relation identifying top and bottom
in an inverse image. Exact removal therefore requires a $G_\delta$.

**Exact solution theorem.** For a faithful law, a solution of $P$
removing $G$ exactly exists iff

$$
       Z\le G,\qquad G\text{ is }G_\delta,\qquad \mu^*(G)=0 .
$$

One sufficient integer realizes any such choice. One bounded
continuous price request gives exactly the same reports. For an
unfaithful law, the three conditions realize the relative statement
that $Y$ is removed iff $Y\wedge R\le G$. Literal exactness also
requires $Y\wedge R\le G\Rightarrow Y\le G$ for every $Y$.
See [`ClosedAnswers.enlarge`, `exact_label`, `exact_iff`,
`exact_price_iff` and `exact_faithful_iff`](../LocaleLean/Integration/ExactAnswers.lean).

Here is the construction.

1. Take all old open neighbourhoods of $G$ whose complements
   are good events. Their meet agrees with $G$ inside $R$.
   Indeed, for any neighbourhood $O(V)$ of $G$ and good closed
   $(JU)^c$, use $O(V\vee U)$. Distribute this fixed finite join
   over the meet defining $Z$ and use $Z\le G$.
2. Extract countably many such opens $U_i$. Each open condition
   on a meet needs only countably many generating congruences,
   and $G$ is specified by countably many open conditions. Compare
   Manuell [Corollary 2.53](manuell_congruence_frames.pdf).
3. The closed events $F_i=(JU_i)^c$ cover $1$ in $B$ by nullity.
   Report the first $i$ with $F_i$. This removes $Y$ precisely
   when every $C_{F_i}$ misses $Y$. For the forward implication
   the first-success cells are charts. Each finite prefix of the
   cover has the same union as the corresponding prefix of cells.
   Carriers preserve finite joins. The converse uses the cover
   by the cells. This proves the precise relative assertion.

For tasks closed under finite unions there is no positive cost
floor even if **all** removals must be preserved. Group the original
indices into finite blocks by searching rapidly increasing prefixes.
Choose the prefixes so that the mass of each remaining tail is
summably small. The new integer has precisely the same regions of
boundedness as the old one, and generates a subfamily of the old
reports. The removal test of the preceding paragraph depends only
on the regions of boundedness. See [`compress`, `cheap_same_removals`
and `ClosedAnswers.cheap_exact_iff`](../LocaleLean/Integration/CheapAnswers.lean).
The units here are expected nonnegative integer values. This is
independent of waiting time and the length of an actual code.

## Measuring how many tests suffice

For a nonempty index type $I$ and feasible $P$ with cofinal closed
answers, these conditions are equivalent.

1. There are $G_\delta$ sublocales $G_i$ with $R\wedge\bigwedge_i G_i=Z$.
2. There are countable lists $W_{i,n}\in P$ whose pooled lower set
   $Q=\{D\mid\exists i,n,\ D\le W_{i,n}\}$ satisfies $P\subseteq\rho Q$,
   where $\rho$ is priority resolution.
3. There are fitted solutions $S_i$ such that the sublocales they
   all remove are exactly those with $Y\wedge R\le Z$.
4. The same is possible with each $S_i$ generated by a sufficient
   integer. If $P$ is closed under finite joins, all the means can
   lie below the same prescribed positive bound.

To get the lists from the factors, apply step 1 and step 2 of the
construction to each $G_i$. The obstruction of the pooled task is
at most $Z$, so its priority closure contains $A_Z$. In the reverse
direction take neighbourhoods of $Z$ missing the listed events.
Any common part of these neighbourhoods is avoided by all of $Q$,
hence by $\rho Q$, which forces the required upper bound.
From observers to factors, enlarge their individual removal of $Z$
to a $G_\delta$. Conversely first intersect all the proposed factors
with one fixed null $G_\delta$ containing $Z$, and use the relative
exact solution theorem. This proves the assertions in
[RemovalSize](../LocaleLean/Integration/RemovalSize.lean).

If $P$ is a common deadline task, with separately available rows,
a countably based old observer and $Z\ne0$, **each of these conditions
is equivalent to $I$ indexing a dominating family**. This uses
`deadline_size`. In particular every countable sample of solutions
has additional common removals (`extra_removal`). Another sufficient
integer can retain some of the additional region. One cannot infer
the exact forced removals by examining just the sample.

## Why eventual domination appears

Consider more generally increasing event regions $v_{k,n}$.
Assume each row can be answered locally by the old observer and put

$$
 P=\{D\mid \forall k\,\exists n,\ D\le v_{k,n}\}.
$$

For the **upper bound**, one schedule $g$ yields a countable menu.
Its $n$th member is the greatest event below all $v_{k,\max(n,g(k))}$.
Every good event whose schedule is eventually bounded by $g$ lies in
that menu. Use $n$ to absorb the finitely many exceptions. Thus a
dominating family exhausts $P$ even by ordinary containment.

For the **lower bound**, suppose priority resolution fails. There is
$D\ne0$ on which every nonempty relatively open part fails some row.
For a fixed countable basis a single array of row indices $K(i,j)$
can be chosen with the following property. For every proposed rate
$f$ there is a nonzero **good** $E\le D$ such that for every $V$
meeting $E$, any $g$ bounding the rows on $JV\wedge E$ eventually
must satisfy

$$
  f(j)<\max_{i\le j}g(K(i,j))\quad\text{for all sufficiently large }j .
$$

The rows in this estimate are fixed **before** $f$.
[SlowPieces](../LocaleLean/Integration/SlowPieces.lean) proves this
by two diagonal arguments. Replace the separate covers by their
increasing finite prefixes. For each relevant basic report choose
a nonzero subevent surviving one stage in every row. On the basic
report with its first $j$ such stages imposed some row $K(i,j)\ge j$
is still unbounded. Once $f$ is given, reserve nonzero witnesses
to these violations from stage $j$ onwards. In constructing the
final event, a surviving basic report may have to be shrunk to fit
the bounds already imposed. Activate a new basic subreport there
and keep its reference bounds in all subsequent stages. Each stage
must accommodate only finitely many active bounds. This ensures
the delay survives every old open restriction that still meets $E$.

One schedule eventually bounds every member of a countable list
of good events, by a finite diagonal maximum. If $E$ above has
even one nonempty relatively open part below an event in the pooled
lists, the displayed estimate forces one of the corresponding
decoded schedules to dominate $f$. Hence the family must be
dominating. See [`Slow.force`, `Slow.lower_bound` and `Slow.upper_bound`](../LocaleLean/Integration/MenuSize.lean).
This lower bound applies even to nonclosed validity regions.

## No small nonempty part of the obstruction

A factorization of a **part** of $Z$ does not give good lists for
the whole task. The preceding argument alone would miss this case.
The additional theorem [`meets_good_piece`](../LocaleLean/Integration/DenseSchedules.lean)
says that on a countably based observer every nonempty sublocale
inside $C_D$ given by fewer than $\mathfrak d$ relative $G_\delta$
factors meets $C_E$ for some $E\le D$ answering all the questions of
any sequence of separately locally available ideals on $D$.

First find a nonzero subevent on which all the given old opens are
relatively dense. This uses the largest measured open vanishing on
the sublocale. The separate covers again give countably many stage
constraints. For each basic report and each finite stage, density
supplies a smaller basic report inside a requested dense open.
Each factor now specifies a function of the stage, bounding the
indices needed for its first finitely many open tests and basic
reports. Since these functions do not dominate, choose a single
increasing bound exceeding each of them arbitrarily late. Preserve
the reference schedules of the basic reports reached under that
bound, together with the active bounds of the preceding argument.
All the open tests stay dense on a common good subevent. Its clear
sublocale witnesses the claimed contact.

Every good event for deadlines has carrier disjoint from $Z$.
Consequently no such small nonempty intersection can lie inside
$Z$ (`deadline_factors`). Every nonempty intersection of $Z$ with
one more $G_\delta$ has exactly the original complexity
(`deadline_meet_size`). No regularity of $X$ was used.

## Comparing solutions by removal alone

Order successful observers towards fewer removals. A comparison
$S\preceq T$ means every sublocale removed by $T$ is removed by $S$.
For the nonempty deadline obstruction this order is Tukey equivalent
to eventual domination. It has the same minimum size of an unbounded
family $\mathfrak b$ and of a cofinal family $\mathfrak d$. This
holds already for sufficient integers in any fixed positive budget,
and for all fitted solutions. See
[`ClosedAnswers.removal_order` and `deadline_order`](../LocaleLean/Integration/RemovalProfiles.lean).

This result allows **open** violations. The
[order of whole report families](SOLUTION_ORDER.md) has the same
Tukey type under the separate hypotheses there, which include
clopenness. Two observers can agree on removals even when their
reports differ. For open violations two solutions can even fail
to have a common solving subfamily of reports
([the fan example](MINIMAL_OBSERVERS.md#two-solutions-that-cannot-be-weakened-together)).

For the stake, the original late-change argument says that no nonzero
old report supports all deadlines. Applying it to the whole event
refutes priority resolution. This supplies $Z\ne0$ for every theorem
above. The continuous limiting price and empty divergence remain
intact throughout.
