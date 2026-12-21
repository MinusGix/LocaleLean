# When does a task have a weakest observer?

In the [reversing-stake game](LOCAL_CONVERGENCE.md) you can ask for any
accuracy and get a local deadline. Change the order of moves. First give
a report, then let someone ask for any accuracy. No nonempty old report
works. One integer of arbitrarily small mean suffices.

**There is no minimal refinement for this task.** A countable list of
solutions always has a common strictly weaker solution, even one within
any positive budget on the expected integer label. And within a given
solution, any countable list of extra reports can be omitted at once.
See [the order of solutions](SOLUTION_ORDER.md) for the proof and
the complementary universal property when the schedule is specified.

The first step [in Lean](../LocaleLean/Integration/StakeRefinements.lean)
is to show that each additional report can be avoided separately.

The proof gives two general results. One tests whether a class of
questions allows a common cover. The other constructs the only possible
least observer for a deadline problem and tells us exactly when it works.
See the [research map](OBSERVERS.md) for the earlier theorems, alternative
models and open problems.

## What counts as answering?

Let $X$ be a σ-frame of reports. Say $P(q,W)$ when report $W$ suffices
to answer question $q$. Require that shrinking $W$ preserves sufficiency.
For example, take answer regions $U(q,a)$ and put

$$
P(q,W) \iff \exists a,\ W\le U(q,a).
$$

If $U$ lives in a larger event algebra, use the image of $W$ in this
inequality. Equivalently replace each event by its observable interior.

| Ability | Quantifiers |
|---|---|
| Individual answers | $\forall q\ \exists (W_i)_i$ covering $1$, $\forall i\ P(q,W_i)$ |
| Common local certification | $\exists (W_i)_i$ covering $1$, $\forall i\ \forall q\ P(q,W_i)$ |
| One answer per question everywhere | $\forall q\ P(q,1)$ |

Covers here are countable. In the middle row the answer can depend on
both indices. Two reports can overlap and give different valid answers.
A single-valued continuous decision on the whole locale requires
compatible answers, for example a disjoint open partition. A reported
answer table on a patch is stronger data than its mere existence.

For a frame with the countable subcover property and nonempty answer
menus, classical choice identifies the middle row with

$$
\bigvee_{f\in\prod_q A_q}\ \bigwedge_q^X U(q,f(q))=1.
$$

Choose a table on each patch in one direction. In the other, take a
countable subcover of the table regions. A bare σ-frame need supply
neither these meets nor the generally uncountable join over tables.
The cover formulation works there directly. The Lean predicate
`Certification.Common` keeps $\forall q\,\exists a$ inside each patch.
Producing tables needs choice for the question index, or explicit
selection data. Even on the two-element frame, passing from inhabited
menus to a table for arbitrary families implies the corresponding choice
principle. The proofs below are classical.

In the faithful finite measured setting, countable subcovers follow
from `Conditioning.countable_join`. If $B$ is the full event algebra and
$I$ the observable interior, the meet of observable events in $X$ is

$$
\bigwedge_q^X U_q=I\left(\bigwedge_q^B U_q\right).
$$

[ObserverFrame](../LocaleLean/Integration/ObserverFrame.lean) checks
both displayed identities, including the case of validity in a larger
event algebra. For example,
write the old alarm as an increasing union of clopens $C_n$. The event
meet of $C_n^c$ is quiet forever, of mass at least half. Its old
observable meet is zero. Intersecting **open sublocales** is a third
operation. Even a dense nonempty null sublocale can remain when the
event meet is zero.

## A single schedule for a given task

**Lean, [`common_iff_eventually`](../LocaleLean/Integration/Certification.lean).**
Let $U(k,n)$ increase in $n$ and cover $1$ for each $k$. A larger
answer remains valid. For example $U(k,n)$ may be the largest old
report excluding swings above tolerance $1/(k+1)$ after time $n$.
On **any σ-frame**, a common cover exists exactly when there is one
schedule $f:\mathbb N\to\mathbb N$ and a countable cover $W_i$ with

$$
\forall i\ \exists m_i\ \forall k\ge m_i,\quad W_i\le U(k,f(k)).
$$

Given answers $n(i,k)$ on a common cover, take
$f(k)=\max_{i\le k}n(i,k)$. This works from $k=i$ on patch $i$.
Conversely, on patch $i$ there are only $m_i$ unanswered questions.
Refine that patch by the finite intersection of their covers, then
flatten the countably many refinements. The resulting patches answer
all questions.

In a frame with countable subcovers the criterion can be written
$\exists f,\ \bigvee_m\bigwedge_{k\ge m}^X U(k,f(k))=1$.
The schedule is shared. How far along the schedule one must start
still depends on the report. For the reversing stake, every schedule
fails even on a single nonzero old patch. Otherwise the finite-prefix
argument would produce a nonzero uniform patch. This last deduction
uses the old no-patch theorem.

## Promotion for a class of questions

**Lean.** Assume $X$ has a countable basis $B_i$ detecting every failed
inclusion. If $V\nleq U$ some $B_i\le V$ also escapes $U$. Suppose every
question in a class is individually available and sufficiency is
downward closed. Then

> Every sequence of questions from the class admits a common cover
> if and only if a single countable cover works for the entire class.

For each basic report that fails some question, choose one that it
fails. A cover working for the chosen sequence can contain only basic
subreports that answer **all** questions. These successful basic
reports therefore cover. If the class is empty take the top report.
This proof also shows how to refute promotion by just countably many
questions. See [`promotion_iff`](../LocaleLean/Integration/Certification.lean).

Two specializations explain why the shape of the answer menu matters.

* **Increasing menus, checked.** Let questions be increasing open covers
  $U_0\le U_1\le\cdots$ of the top. An answer gives one sufficient
  index. By `increasing_iff`, promotion holds for all countable arrays
  precisely when the top has a countable cover by $W$ such that every
  increasing cover has a member above $W$. With countable subcovers
  this is $W\ll 1$ in the usual directed sense. Extract a countable
  subfamily with the same join from a directed cover and take successive
  upper bounds in the original directed set. Compactness of the top
  suffices by taking $W=1$. For a **particular** array, the test is
  whether the basic reports bounded in every row cover. This last
  equivalence uses downward closure and the same basis argument.
  For regular observers see [the local compactness criterion](IDEAL_PROMOTION.md)
  and [a single testing martingale](MARTINGALE_OBSERVERS.md).
* **Arbitrary binary covers, checked.** For any faithful finite fitted
  observer, promotion for all sequences of binary open covers holds
  exactly when observable Boolean atoms cover the top. A single sequence
  of old binary covers already detects this on all event patches. The
  proof requires no countable basis. For a given family of mutually
  exclusive answers there is a sharper test by the atoms of their
  joint σ-algebra. See [answer tables](ANSWER_TABLES.md).

For a familiar separation take a convergent sequence with its limit
point, giving every point positive mass with finite sum. Its compact
top gives promotion for increasing covers. Its limit atom is not open,
so binary promotion fails. Conversely a complete atomless probability
algebra with **all** events observable has increasing promotion. For
each row choose a stage missing mass below $\varepsilon 2^{-k-1}$,
then intersect the chosen stages in the Boolean algebra. Repeat with
$\varepsilon$ tending to zero. Faithfulness gives a cover. This last
example shows why the basis hypothesis matters for the universal-cover
conclusion. On the fair-coin algebra any positive event can be split
into infinitely many positive pieces. The partial unions together with
the outside form an increasing cover with no member containing that event.

## Computing the reports that every solution must have

**Lean.** Fix a finite valuation on a fitted $X$. Write $J$ for the
map of its opens into the measured Boolean hull $B$.
Take old opens $A_{k,n}$ decreasing in $n$ for each $k\in\mathbb N$.
They mean that a violation can be witnessed at or after stage $n$.
A patch $W\in B$ is **good** when

$$
\forall k\ \exists n,\quad W\wedge J A_{k,n}=0.
$$

A solution covers $1$ by countably many good observable patches.
A refinement here contains the old reports and arises from a fitted
measured locale generating the same $B$, in the sense of
[`ObservationInterior.Arises`](INTERIOR_REPRESENTATION.md). We never
enlarge the experiment by fresh randomness.

Compute a family $T$ directly from $X$ and $A$.

1. Consider every old open $E$ such that $\forall k\ \exists n,\ A_{k,n}\le E$.
   Then $(JE)^c$ is good. The converse holds for faithful valuations.
2. Include $F\in B$ in $T$ when for each such $E$ some old $V$ satisfies
   $F\vee JE=JV\vee JE$. In other words $F$ restricts to an old open
   on every good old closed region. The choice of $V$ can vary with $E$.

**Weakest-refinement theorem.** A least fitted refinement solving the
task exists **if and only if the good members of $T$ cover**. When it
exists its reports are exactly $T$. No basis, generating filtration or
prior solvability assumption is required.

* [`On.closed_region` and `TraceOpen.forced`](../LocaleLean/Integration/DeadlineRefinements.lean).
  Any good $W$ lies inside a good old closed region. Choose one deadline
  $n_k$ per row and take $E=\bigvee_k A_{k,n_k}$. On $W$, every member
  of $T$ thus agrees with an old open. Intersect with each patch of a
  solving cover and take the countable union. Every solution contains $T$.
* [`Solves.null` and `traceOpen_iff`](../LocaleLean/Integration/DeadlineRefinements.lean).
  If any solution exists the persistent violation sublocale has outer
  mass zero. A test outside $T$ fails the restriction condition on
  some $(JE)^c$. By the earlier [tail theorem](ALMOST_SURE_LAWS.md)
  arbitrarily small exceptional opens suffice for all questions.
  Intersect each with $E$. Both complements are good and their union
  is good, since we can take the larger deadline in each row. Use
  [`cheap_index`](../LocaleLean/Integration/DeadlineIndex.lean) on
  these constrained exceptions. All the new bits are fixed on $(JE)^c$,
  so every generated test there agrees with an old open. Our proposed
  test is still missing. This works within **any** positive mean budget.
* [`trace_refinement` and `least_fitted_iff`](../LocaleLean/Integration/TraceObserver.lean).
  The restriction condition is closed under finite meets and countable
  joins. Closed density passes from the old reports. Fitness takes an
  extra argument, given below. Thus if $T$ solves, it qualifies. If a
  least solution exists, the two previous steps force equality with $T$.

### Why the candidate is fitted when it solves

A good $W\in T$ has the form $JV\wedge (JE)^c$ for old $V,E$.
To separate $W\nleq B_0$, observe that $JV\nleq B_0\vee JE$.
Apply relative separation for the original measured reports
(`Refinement.separatesAt` applied to `original`). Obtain old $C,D$
with $JV\vee JC=1$, $JD\nleq B_0\vee JE$ and $JD\wedge JC\le B_0\vee JE$.

Use $J(E\vee C)$ as the new cover of the outside and $JD\wedge W$
as the witness. They meet only inside $B_0$. If the witness lay in
$B_0$, splitting $JD$ by the cover $W\vee J(E\vee C)=1$ would give
$JD\le B_0\vee JE$, a contradiction. For a general
$F\in T$ escaping $B_0$, intersect with one good cover member on
which it still escapes. This proves the relative separation used by
the representation theorem. It avoids assuming that arbitrary
intersections of fitted report frames are fitted.

### When no extra test is forced

**Lean.** Add faithfulness and a countable basis and assume that for each $k$ separately,
a cover of old opens supplies deadlines. Then $T$ is **exactly** the
old reports. Hence a weakest refinement exists precisely when the old
observer already solves the common task. The proof even applies to any
class admitting the original observer and all the cheap integer
refinements for some fixed positive budget.

Here is the diagonal step in [`obstruct_trace`](../LocaleLean/Integration/DeadlineRefinements.lean).
Suppress $J$ in the notation. Fix a proposed new test $F$, and let $I$
be the greatest old open below it.

1. Choose an old $U$ so small that $F\nleq I\vee U$, and for each $k$
   an old $G_k$ with $G_k\vee U=1$ on which a deadline $n_k$ works.
   To do this, keep a finite part of each row cover with almost full
   mass. Use the small-overlap lemma to cover its outside by an old
   open. Sum the error budgets. The $G_k$ need not have a common open
   neighbourhood of $U^c$.
2. Enumerate the basis as $B_i$. Set $R_i=B_i\wedge\bigwedge_{k\le i}G_k$.
   Whenever $R_i\nleq F$, choose $T_i$ with good complement and mass
   smaller than the mass of $R_i\wedge F^c$. This keeps
   $R_i\nleq F\vee T_i$. Otherwise set $T_i=1$.
3. Enlarge $n_k$ until $A_{k,n_k}\le T_i$ for every $i<k$, only finitely
   many constraints. Put $E=\bigvee_k A_{k,n_k}$. Then $E\le U$ and
   $R_i\wedge E\le T_i$. Early rows miss $R_i$ by construction and later
   rows respect its reservation.
4. Suppose $F\vee E=V\vee E$ for some old $V$. Then $V\nleq I\vee U$.
   Choose $B_i\le V$ escaping $I\vee U$. We get $R_i\le F\vee T_i$,
   so the reservation implies $R_i\le F$. Hence $R_i\le I$, forcing
   $B_i\le I\vee U$ since the finite intersection of neighbourhoods
   covers together with $U$. This contradiction excludes $F$ from $T$.

The distinction between *each* and *all* is essential here too.
Every new test can be omitted separately. Omitting them all in one
solution would solve the problem on the original observer.

### Two ends of the criterion

For [late ringing](ALMOST_SURE_LAWS.md#empty-failure-can-still-leave-no-local-deadline)
a single row fails local availability. A deadline cover is equivalent
to adjoining the complement of the alarm. The indicator refinement
is least. In contrast the reversing stake satisfies separate availability
and has no good nonzero old open. Its failed promotion therefore implies
the stronger avoidance result above. The existing
[`cover_cauchy_iff`](../LocaleLean/Integration/CauchyCriterion.lean)
converts the swing bounds on that very cover into local uniform
convergence to a continuous version. Merely requesting the continuous
limit would impose no new test for this game.

Separate avoidance alone leaves open whether some solutions are
minimal. The [schedule theorem](SOLUTION_ORDER.md) answers this for
clopen alarms, and hence for the reversing stake by using its one-step
jump tests.
