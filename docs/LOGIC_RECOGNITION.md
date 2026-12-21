# Recognizing observers from the tasks they solve

A [task nucleus](TASK_LOCALE.md) $n$ gives a rule for success on
every event $D$ of the fixed Boolean algebra $B$. If $P$ is a
hereditary task, the rule accepts $P$ on $D$ when $D\in n(P)$.
Write $O=JX$ for the original reports. Assume $j_O\le n$, so every
relative cover using old reports is allowed. When does an actual
fitted observer give this rule?

There is a criterion involving binary menus, countable covers,
obstructions indexed by **pairs of events**, and the same separation
test as in the original interior representation. It determines the
observer uniquely. The proofs are in [LogicRecognition](../LocaleLean/Integration/LogicRecognition.lean)
and [RebuildLogic](../LocaleLean/Integration/RebuildLogic.lean).

## Step 1. Read off candidate reports

Write $[A,C]=\downarrow A\cup\downarrow C$. Put

$$
  T_n=\{A\mid \forall G\in O,\quad
           A\vee G=1\ \Longrightarrow\ n([A,G])=\top\}.
$$

Only the second alternative has to be old.
For **any** report family $S$ containing $O$, closed under finite
meets and countable joins, $T_{j_S}=S$. Indeed, any $A\in S$
passes these tests. Conversely, let $V$ be the largest $S$-report
in $A$. Each successful test gives $V\vee G=1$. Thus $V$ covers
every old-closed subevent of $A$, so $A\le V$ by the closed normal
form. Fittedness of the larger report family is unnecessary for
this recovery.

There is a relative version. Passing every test on $D$ means
precisely that $A\wedge D$ agrees with an $S$-report on $D$.
Use the largest $S$-report contained in $A\vee\neg D$. In particular
if $r(P)$ is the open request for a task, then $T_{r(P)}$ is its
[trace family](OBSERVER_LATTICE.md). For the priority rule of
[TASK_LOCALE](TASK_LOCALE.md), every event passes. One can always
take the old second alternative first and handle the remainder
by the first answer.

See `relative_binary_old` in [TaskLocale](../LocaleLean/Integration/TaskLocale.lean)
and `candidates_range`, `candidates_relative`, `candidates_request`,
`candidates_resolution` in LogicRecognition.

## Step 2. Two tests for relative success

**Cover test.** For every sequence $W_i\in T_n$ require

$$
          \bigvee_i W_i\ \in\ n\left(\bigcup_i\downarrow W_i\right).
$$

This asks for a member of the family on its union. It is a
countable requirement even when the algebra is not countably based.

**Failure test.** Require $n(\varnothing)=\varnothing$. For
$0<E\le D$ let

$$
 M(D,E)=\{F\mid
    \forall A\in T_n,\quad A\wedge D\le F\ \Longrightarrow\
                                      A\wedge E=0\}.
$$

Require $D\notin n(M(D,E))$. No candidate restricting on $D$ to
a good region of this task can reach $E$. The rule must detect that
failure. The separate empty-task test matters because the empty
lower set and the lower set $\{0\}$ are distinct.

Together the two tests are equivalent to the full formula

$$
 D\in n(P)
 \iff
 \exists (W_i)\subseteq T_n,\qquad
 D\le\bigvee_i W_i,\quad W_i\wedge D\in P\text{ for all }i .
$$

For the reverse implication use the cover test, intersect the task
with $\downarrow D$, and use preservation of binary meets by the
nucleus. For the forward implication take the join of all candidates
good relative to $D$. A residual $E>0$ gives $P\subseteq M(D,E)$,
contradicting the failure test. The faithful finite event law gives
countable extraction. The empty-task condition justifies padding
a short list with zero candidates.

The candidates contain $O$ and are closed under binary meets by the
nucleus laws. The cover test then gives closure under countable
joins. For the candidate test of a union against an old $G$, add
$G$ as one more member of the listed cover.

## Step 3. Fitted representation

The final test requires that every $A\in T_n$ admits the following
separations. For $A\nleq Z$ in $B$, there are $C,D\in T_n$ with

$$
         A\vee C=1,\quad D\nleq Z,\quad D\wedge C\le Z .
$$

This is [relative separation](OBSERVER_LATTICE.md). Old-closed
density is inherited from the original observer. Thus

$$
 \exists S\ \text{fitted},\ n=j_S
 \iff
 \text{cover test, failure test and relative separation}.
$$

In that case $S=T_n$. The declarations `reconstruct` and
`representable_iff` prove the criterion. It tests the proposed
rule directly, without ranging over candidate fitted observers.

## Rebuilding a rule that fails a test

Generate the report family $G_n$ from $O$ and $T_n$. Define
$\mathcal R(n)=j_{G_n}$. This operation is monotone and idempotent. It is allowed to move in either direction.

Since $T_n$ is closed under finite meets, every generated report
splits as a countable join of candidates. Splitting every member
of a relative cover preserves success by heredity. Consequently
$\mathcal R(n)$ is precisely the right side of the relative cover formula
above. In particular

| Condition | Equivalent comparison | Consequence for a fitted observer $S$ |
|---|---|---|
| Cover test | $\mathcal R(n)\le n$ | $j_S\le n$ iff $S\subseteq T_n$. The greatest such observer is the fitted core of $T_n$. |
| Failure test | $n\le \mathcal R(n)$ | $n\le j_S$ iff $T_n\subseteq S$. When $G_n$ is fitted, it is the least such observer. |

The following special cases explain why the two directions differ.

* An open request $r(P)$ always passes the cover test. It passes the
  failure test iff the raw trace family solves $P$. Hence a task whose
  traces fail to cover has strictly more relative successes in its
  open request than its forced reports can support. The
  [fan](BINARY_OBSERVERS.md#unique-minimal-no-least) is an example.
  When the raw family solves, the remaining issue is fittedness.
  The [parity example](OBSERVER_LATTICE.md) exhibits exactly this
  obstruction.
* Priority resolution passes the failure test. It passes the cover
  test iff every nonzero event has a nonzero part all of whose
  subevents are relatively old-open in the original event. Thus its
  binary outcomes alone always reconstruct full observation, while
  its successes on larger tasks can fall short.
* Every meet $m=\bigwedge_i j_{S_i}$ passes the cover test.
  Its candidates are the raw intersection of reports. So the
  observer meet has those reports after taking their fitted core.
  The equality $m=j_{\bigwedge_i S_i}$ requires the failure test and
  separation. This statement uses the whole frame of nuclei, where
  the empty meet is the inconsistent rule. To compare complete
  lattices use the interval topped by full logic as in
  [universal leastness](UNIVERSAL_LEAST.md).
* For a join $n=j_O\vee\bigvee_i j_{S_i}$ the failure test always
  passes and $\mathcal R(n)=j_{\bigvee_i S_i}$. Each contributing observer's
  reports pass the binary tests, while every new candidate belongs
  to the actual observer join by monotonicity. This gives both
  inclusions after generation. The cover test is exactly the missing
  condition for equality. The [reversing stake](TASK_LOCALE.md)
  shows the gap even along an increasing sequence of decisions.

The main Lean names are `rebuild_iff`, `rebuild_mono`,
`rebuild_idempotent`, `accepts_iff`, `detects_iff`,
`AcceptsCovers.greatest`, `DetectsFailure.least`, `rebuild_join`,
`join_accepts_iff`, `candidates_meet` and `meet_eq_iff`.

An open structural question is which smaller classes of tests
detect the same failures. The binary tests recover reports and
even the whole order among observers. They cannot by themselves
check countable localization for a proposed rule.
