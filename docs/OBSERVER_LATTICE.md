# What information does a task force?

Fix a finite valuation $\mu$ on a fitted σ-frame $X$. Write
$J:X\to B$ for its map into the faithful Boolean hull. A **report**
is an event we can certify positively. Our refinements retain all the
old reports $JX$ and the same event algebra $B$. The order is inclusion
of report families. It compares all the observations available after a
change, regardless of their labels or the sequence of acquisitions.

For a task with a downward closed family $P$ of good events, compute

$$
T_P = \{F\in B\mid \forall D\in P,\ \exists V\in X,\
                         F\wedge D = JV\wedge D\}.
$$

**Weakest-observer theorem.** Take the largest fitted part of $T_P$.
There is a least fitted solution exactly when its good reports cover
the top. In that case this fitted part is the least solution. No
countable basis, generating filtration or old faithfulness is required.
The criterion is internal to the events, old reports and task. In
particular it does not quantify over ways of solving the task.

The lattice, task theorem and counterexample below are checked in Lean.
See [the survey](OBSERVERS.md) for the baseline, terminology and references.

## Three operations on families of reports

A report family $S$ contains $JX$ and is closed under binary meets and
countable joins. In this measured setting each such family has a greatest
report below each event. Take a countable subfamily achieving the supremum
of the mass of finite unions. A further report increasing the join would
strictly increase its mass. This uses the finite faithful law **on the
hull**. The resulting box is right adjoint to inclusion.

The [interior representation theorem](INTERIOR_REPRESENTATION.md)
requires closed order density and relative separation. Closed density is
inherited here, since every event is a countable union of complements
of old reports. Thus one can test representability by separation alone.

1. **Generate.** Adjoin specified events to $JX$ and close under the
   report operations. This can fail to be fitted.
2. **Separate.** Write $s_S(A)$ for the following test. For each
   $Z\in B$ with $A\nleq Z$ find $C,D\in S$ such that

   $$
   A\vee C=1,\qquad D\nleq Z,\qquad D\wedge C\leq Z.
   $$

   The comparison $Z$ can be any event. For a fitted family and
   observable $A$, apply ordinary relative separation to $\Box_S Z$.
   Since $D$ is observable, $D\leq Z$ would imply $D\leq\Box_S Z$.
   This strengthening allows one to change the family of reports.
3. **Take the fitted part.** For any collection $T$, let
   $\operatorname{Fit}(T)$ be the greatest fixed point of
   $W\mapsto\{A\in T\mid s_W(A)\}$. Concretely, keep $A$ if it
   belongs to some $W\subseteq T$ such that every member of $W$
   has its separation witnesses in $W$. The witness set need not be
   closed under any operations. This is a description by inequalities,
   with no claim of a finite decision procedure.

### Why there is a complete lattice

The separation test is monotone in the available witnesses. It passes
to countable joins of tests, since failure to lie below $Z$ already
occurs in one summand. For a binary meet $A\wedge E\nleq Z$, first
separate $A$ against $Z\vee E^c$ with witnesses $C,U$. Then separate
$E$ against $Z\vee U^c$ with witnesses $L,V$. The two new witnesses
are $C\vee L$ and $V\wedge U\wedge E$. This uses Boolean complements
only in the ambient comparisons.

Thus if the generators have witnesses in the generated family, so do
all reports. In particular, adjoining any collection of decisions
(both a test and its complement) is allowed. If $T$ is a report family,
generating from $\operatorname{Fit}(T)$ stays inside $T$ and gives a
fitted family. By maximality the result is $\operatorname{Fit}(T)$.
This proves that the fixed point itself is a report family.

| Operation above the base | Reports |
|---|---|
| Bottom | $JX$ |
| Top | $B$ |
| Least common refinement | Generate from the union |
| Greatest common capability | $\operatorname{Fit}$ of the intersection |

This is the `CompleteLattice` on `TailLaw.Observer μ fit`.
[ObserverLattice.lean](../LocaleLean/Integration/ObserverLattice.lean)
proves `generated_refinement`, `fitCore_iff`, `fitCore_greatest`,
`join_reports` and `meet_reports`. The join result is closely related
to Picado and Pultr, *Frames and Locales*, V.6.4.1(b) on fit subframes.
The proof above works directly with the measured σ-frame criterion.

The order also has a [description by measured maps](CONDITIONING_STAGES.md).
Each observer has a faithful fitted representative $b:X\to Y$ whose
Boolean extension is an isomorphism. Between two such representatives,
inclusion of reports is equivalent to the existence of a unique measured
map over $X$. In both statements arrows act on tests. See
[ObserverMaps.lean](../LocaleLean/Integration/ObserverMaps.lean),
`HullPlacement.realizes`, `refinement`, `factors_iff` and `iso_of_eq`.

## Which part is forced?

Let $U(q,a)\in B$ be the event on which answer $a$ to question $q$
is valid. Questions and answer sets can have arbitrary cardinality.
The answers may depend on the question. Put

$$
P = \{D\mid \forall q,\ \exists a,\ D\leq U(q,a)\}.
$$

A solving observer admits a countable cover by reports in $P$. Each
report supports an answer to every question. Different reports can
support different answers, even on overlaps. Validity is fixed in the
ambient algebra, so the observable part of a validity event can grow as
the observer changes. No particular presentation by questions is needed
for the theorem. Downward closure of $P$ suffices.

If the good events cover at all, the literal intersection of the fitted
solving families is $T_P$. Two arguments give the equality.

* **Gluing.** On a good report $W_i$ of a solving cover, $F\in T_P$
  agrees with an old test $JV_i$. Hence
  $F=\bigvee_i(JV_i\wedge W_i)$ is observable.
* **Isolation.** Given a good $D$, place it first in any countable
  good event cover. Remove earlier terms to make a disjoint partition.
  All cells are still good by downward closure. Disclose the index of
  the cell. The generated observer is fitted since it adjoins decisions.
  On $D$ all label tests are constant, so all generated reports agree
  there with old ones. This solver omits any report failing the trace
  condition on $D$.

Thus the intersection of just the observers obtained by disclosing
one sufficient integer is already $T_P$. The trace family is closed
under the report operations. Its fitted part is the greatest fitted
lower bound of all solvers when there are any. A least fitted solver,
if it exists, therefore has to be **exactly** $T_P$. Equivalently one
can simply test whether the fitted part solves. If there is no good
event cover, even full observation fails.

These assertions are proved in
[TaskRefinements](../LocaleLean/Integration/TaskRefinements.lean),
especially `EventTask.isolate_label`, `traces_by_labels`, `traces_iff`,
`greatest_lower_bound` and `least_iff`.

## Two passes suffice on a good event

There is a direct way to test for a least observer without finding a
greatest fixed point. For each $A\in B$ take the greatest $W\le A$
such that for every $D\in P$ there exists $V\in X$ with

$$
W\wedge D\le JV,\qquad JV\wedge D\le A.
$$

Call the result $L(A)$. Such $W$ are closed under countable joins,
hence have a greatest member. In complete Boolean notation this says

$$
L(A)= A\wedge\bigwedge_{D\in P}
      (D^c\vee\Box_X(D^c\vee A)).
$$

Here $\Box_X$ is the old interior. The right-hand side takes the
largest possible $JV$ separately for each $D$. This formula is an
order-theoretic reading of the Lean inequalities.

**For every good $A$, the largest member of $T_P$ below $A$ is
$K(A)=L(L(A))$.** Indeed $L$ is monotone and its fixed elements are
exactly the traces. Every such element below $A$ therefore lies below
$K(A)$. In the second pass, take $D=A$ and get a single old $U$ with

$$
K(A)\le JU\wedge A\le L(A).
$$

For any other good $D$, take the witness $V$ from the first pass.
Then $(JU\wedge A)\wedge D=J(U\wedge V)\wedge D$. Thus $JU\wedge A$
is a trace itself and the first inequality is equality. The proof
uses goodness of $A$ precisely in the second pass. It makes no claim
about two iterations on an arbitrary event.

The exact criterion is now to find countably many good $A_i$ such that

1. the $K(A_i)$ cover the top, and
2. each $K(A_i)$ passes the separation test $s_{T_P}$.

The first condition alone gives $T_P=\langle JX,K(A_i):i\in\mathbb N\rangle$
by gluing. Thus the second condition tests just a generating family.
Every least fitted solution has **countably many additional generators**,
irrespective of the cardinalities of the question and answer types.
See [TracePatches](../LocaleLean/Integration/TracePatches.lean),
`patch_greatest`, `patches_generate`, `least_trace_iff` and
`least_patches_iff`.

One pass can be insufficient even with just two answers. In the
[space with a root, nodes and tips](PRICE_OBSERVERS.md#opposite-results-on-the-same-probability-space)
put $A=$ root and nodes, and $U=$ everything except the root.
Use the menu $A,U$. No node can survive the first pass on $A$,
since any old neighbourhood of it contains tips in $U$. The root
survives, since it lies outside $U$. But no old neighbourhood of the
root cuts $A$ down to just the root. Thus $L(A)$ is the singleton
root and $K(A)=0$. No good trace can cover the root. See
`Atomic.Fan.one_pass`, `two_passes` and `second_menu` in
[OppositeTests](../LocaleLean/Integration/OppositeTests.lean).

### When separation is automatic

Suppose finitely many good events dominate all good events, for
instance when there are finitely many whole answer plans. Then a
solving trace family is automatically fitted. Group a solving cover
according to which of these finitely many events contains the patch.
This gives finitely many good reports covering the top.

To separate $A\in T_P$ against $Z$, start at $W=A$, $E=0$, $V=1$.
Visit each good report $D$ of this finite cover. If $W\wedge D\le Z$,
add $D$ to $E$. Otherwise replace $W$ by $W\wedge D$ and intersect
$V$ with an old test representing $A$ on $D$. At the end
$W\nleq Z$, $W\wedge E\le Z$, $W\le JV$ and $JV\le A\vee E$.
Apply old separation to $JV$ against $Z\vee W^c$. If the witnesses
are $C,F$, then $C\vee E,F\wedge W$ separate $A$ against $Z$.

See [FiniteDescent](../LocaleLean/Integration/FiniteDescent.lean),
`ReportFamily.separates_of_finite`, `EventTask.finite_descent` and
`finite_least_iff`. Finitely many answers **per row** of an infinite
problem do not suffice, as the parity example below shows.
[Decreasing open violations](CERTIFICATION.md) admit a different
descent argument using just old closed good regions.

## Which observers can a task specify?

Call $D$ a chart of a report family $S$ if **every** $F\in S$ agrees
on $D$ with some old report. This defines an antitone correspondence

$$
P\subseteq\operatorname{Charts}(S)
\quad\Longleftrightarrow\quad S\subseteq T_P.
$$

A family $S$ is the least fitted solution of some hereditary task
exactly when it is fitted and **its own observable charts cover**.
Necessity follows because a least solution equals the traces, making
every good patch a chart. For sufficiency ask for a chart. Any solving
cover forces $S$ by gluing. In fact, choose a countable cover by such
charts in $S$. The one question asking which member applies gives
the same least observer. The charts can overlap.

See [TaskObservers](../LocaleLean/Integration/TaskObservers.lean),
`EventTask.polarity`, `induced_iff` and `induced_menu`. For one added
positive test this yields the [opposite-side condition](PRICE_OBSERVERS.md).

## Restricting the mode of acquisition

Display a label $n\in\mathbb N$ as the real $1/(n+1)$. Each of
these values is isolated among the displayed values, so its preimage
is a report. Conversely all price tests are unions of label cells.
The two methods therefore generate exactly the same family. The real
is bounded, and the price representation theorem supplies its old
integrable class. This comparison does not estimate the precision or
time needed to read a label.

Together with isolation this proves that **any feasible hereditary
event task can be solved by one bounded price**. If a least solver
exists within *any* class of fitted observers including all the
sufficient one-label solutions, it is least among all fitted observers.
Restricting to such a class can lose a least solution. It cannot
create a new least one.

For continuous prices, test whether $\operatorname{Price}(T_P)$ solves.
For decisions test $\operatorname{Dec}(T_P)$. These
[greatest subfamilies](PRICE_OBSERVERS.md) have intrinsic descriptions
by cozeros and clopens. See
[LabelPrice](../LocaleLean/Integration/LabelPrice.lean),
`label_price`, `EventTask.solvable_by_price`, `least_unrestricted`,
`least_prices_iff` and `least_decisions_iff`.

## Why the fitted part matters

Here is a counterexample with countably many binary questions and a
countably based, zero-dimensional original observer.

Take $\Omega$ to be the finite subsets of $\mathbb N$. An old basic
report specifies a finite prefix of membership bits. Give every input
positive probability, for instance by summing weights $2^{-(n+1)}$
along an enumeration. Thus the full event algebra is the powerset.
Both parities of the cardinality are dense, since one can toggle an
unused bit beyond the prefix. Write $E$ for the even inputs.

Ask for bit $k$ on odd inputs. On even inputs either answer is valid.
Each question has an old clopen answering cover, by simply reporting
the actual bit. A good event contains **at most one odd input**, so
it lies inside $D_x=E\cup\{x\}$ for some $x$. In particular this
example permits arbitrary event validity sets. They need not be old
opens.

For each $x$, keep the old topology on $D_x$ and make everything
outside it discrete, with $D_x$ itself clopen. Each of these
zero-dimensional fitted observers solves. Their intersection consists
of the sets relatively old-open on every $D_x$, exactly $T_P$.
It still solves. Indeed each $D_x$ belongs to the intersection since
on $D_y$ one needs at most to delete the singleton $\{y\}$.

But no nonempty good report $F$ survives in the fitted part. A shared
neighbourhood of a point contains all even inputs in some old
neighbourhood of that point. Suppose $F\cup C=\Omega$ with $C$ shared.
Given any nonempty shared $D$, choose a nonempty old open $V$ whose
even inputs lie in $D$. There is an odd input of $V$ outside $F$,
as one can exclude a single point and still find odd inputs. It lies
in $C$, so some old neighbourhood of it has all its even inputs in
$C$. Intersecting that neighbourhood with $V$ and using density of
$E$ gives $C\cap D\ne\varnothing$. Thus separation at $Z=0$ is
impossible for $F$ with witnesses in the intersection.

This gives a countable family of fitted solutions whose raw intersection
solves and whose meet has no nonempty good report. In particular there
is no weakest fitted solution. See
[AtomicTraces.lean](../LocaleLean/Integration/AtomicTraces.lean) and
[TraceCounterexample.lean](../LocaleLean/Integration/TraceCounterexample.lean),
especially `Atomic.Parity.strict`, `core_empty` and `no_least`.

## Consequences and limits

* A least observer can require a new test. For example, to decide a
  specified event require an answer on that event or its complement.
  In a solving cover the reports on each side join to that side.
  Adjoining this decision is least.
* Multiple incomparable minimal solutions and the absence of any
  minimal solution are both possible. See [minimality](MINIMAL_OBSERVERS.md)
  and [the order of solutions](SOLUTION_ORDER.md).
* The criterion separates what is forced from how one might observe it.
  It does not optimize a cost, enforce agreement of answers on overlaps,
  or allow the validity events themselves to change with the observer.
  Selection and the use of choice are discussed in [certification](CERTIFICATION.md).
