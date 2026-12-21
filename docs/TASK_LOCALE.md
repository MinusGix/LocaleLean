# Does a mathematical request describe an observer?

A request can have an exact meaning even when no weakest observer
satisfies it. In the frame of nuclei on hereditary tasks it always
has a least solution. The question is whether this solution comes
from a fitted measured observer. This gives both a test for a
single request and a way to understand what fails when one combines
infinitely many requests.

| What is being compared? | Criterion |
|---|---|
| All solutions to one feasible task also solve another | Each good region for the first is covered relatively by old reports good for the second. |
| All capabilities of one observer are available to another | Test only two-answer menus, allowing overlap. |
| A task has a weakest observer | Its open sublocale of the old task space is represented by an observer. The [trace and patch tests](OBSERVER_LATTICE.md) check this using the old reports alone. |
| Observer joins agree with joins of task nuclei for every family | Each nonzero event contains a nonzero piece on which *every* subevent is relatively old-open in the original event. |
| The same question with a countable basis | Equivalently each nonzero event has a relatively open atom. Increasing sequences of single decisions suffice to test this, even the equality tests of one integer of arbitrarily small mean. |

The results below are checked in Lean. The interpretation via open
sublocales uses the standard correspondence between sublocales and
nuclei. The last section distinguishes this from a claim of novelty.

## Events, tasks and two orders

Use a finite valuation on a fitted σ-frame $X$ and its faithful
Boolean hull $J:X\to B$. We keep $B$ fixed. A fitted observer $S$
is a representable family of reports in $B$ containing $JX$.
The old observer is $O=JX$. A task $P$ is a lower set of $B$.
On a region $D\in P$ one already has enough information to give a
valid answer. For example, for a family of questions with regions
$U(q,a)$ one takes $D\in P$ iff for every $q$ some $a$ satisfies
$D\le U(q,a)$. This formulation asks for a common report, with
answers allowed to depend on the question and the report.

The frame $L=\mathrm{Down}(B)$ has inclusion order. A larger task
is **easier**. For an observer $S$ put

$$
D\in j_S(P)
\quad\Longleftrightarrow\quad
\exists (W_i)_{i\in\mathbb N}\subseteq S,\quad
D\le\bigvee_i W_i,\qquad W_i\wedge D\in P\text{ for all }i.
$$

Thus $D$ may be a hypothetical restriction, even if $S$ cannot
observe $D$ itself. The condition for actual solvability is
$j_S(P)=\top_L$. Operationally $j_S$ permits one round of
localization by the reports already available. A second round
adds nothing, since double sequences of reports can be flattened
by taking pairwise intersections. Two tasks can be handled on
a common cover by intersecting the two covers. Consequently
$j_S$ is an inflationary, monotone, idempotent finite-meet map,
a **nucleus** on $L$. This works for σ-frames of reports. It
does not require all the joins of $L$ to be given in $X$.

Larger nuclei correspond to more capabilities and to **smaller**
sublocales. All $j_S$ lie above $j_O$. Meets of nuclei are
pointwise. Joins are calculated by imposing all the corresponding
fixed-point conditions together. Pointwise union of the answers
need not be a nucleus.

## Recovering tasks and observers

Suppose $P$ is feasible, meaning that countably many good events
cover $1$ in $B$. Then

$$
 (\forall S,\ S\text{ solves }P\ \Longrightarrow\
               S\text{ solves }Q)
 \quad\Longleftrightarrow\quad P\subseteq j_O(Q).
$$

For sufficiency, refine each member of a solving cover by the old
relative cover there. For necessity, take any $D\in P$. Put it
first in a countable good cover and disjointize in order. Revealing
the index gives a fitted solution of $P$ whose reports, restricted
to $D$, are all old. A solution to $Q$ there gives the required
old relative cover. Thus just the solutions revealing one sufficient
integer test implication. Two feasible tasks have the same solutions
iff $j_O(P)=j_O(Q)$. With no feasible solution the left side is
vacuous, so feasibility matters.

Conversely one can recover the complete observer order already
from the **binary** tasks. Let $A,C$ be arbitrary events. Write
$\operatorname{Bin}_S(A,C)$ for solvability of
$\downarrow A\cup\downarrow C$. The answers may overlap. Then

$$
\Box_S A\le Z
\quad\Longleftrightarrow\quad
\forall C,\ \operatorname{Bin}_S(A,C)\Rightarrow Z\vee C=1 .
$$

The easy direction follows by bounding reports supporting the
first answer by $Z$. If some $W\in S$ satisfies $W\le A$ and
$W\nleq Z$, relative separation gives $C,D\in S$ with
$W\vee C=1$, $D\nleq Z$ and $D\wedge C\le Z$. This is a
successful menu for which $Z\vee C=1$ would give $D\le Z$.
Hence the complements of such second alternatives have join
$\Box_S A$. This proves that $S\mapsto j_S$ is an order
embedding. Testing only decisions $(A,A^c)$ would see only
the two-sided reports.

See [TaskImplication](../LocaleLean/Integration/TaskImplication.lean),
especially `box_le_iff_binary`, `observer_le_iff_binary`,
`taskNucleus`, `implication_iff` and `equivalent_iff`.

## The least solution among nuclei

In $L$ the open nucleus $o_P$ sends $Q$ to $P\Rightarrow Q$.
Its action restricts attention to the part where $P$ holds. Put

$$
 r(P)=j_O\vee o_P.
$$

This is intersection with the corresponding open sublocale in
the old task space. The general law $o_P\le n\iff n(P)=\top_L$
gives one inequality. The other is precisely the trace criterion

$$
\begin{aligned}
 r(P)\le j_S &\iff S\text{ solves }P,\\
 j_S\le r(P) &\iff S\subseteq T_P,\\
 T_P&=\{F\mid\forall D\in P,\ \exists U\in X,\
                         F\wedge D=JU\wedge D\}.
\end{aligned}
$$

The second equivalence also works relative to an arbitrary observer
$T$ in place of $O$. Its key point is recovery of the restriction
of each report by binary menus. The second alternative can always
be taken old. [Recognition](LOGIC_RECOGNITION.md) proves the
relative statement even for a larger report family without fitness.

For feasible $P$ one has **equality in the larger frame**

$$
 r(P)=\bigwedge_{S\ \mathrm{solves}\ P} j_S.
$$

In fact the same equality holds using only sufficient integer
disclosures. If a nucleus $n$ lies below all those observers, take
$D\in n(Q)\cap P$ and use the disclosure reserving $D$ as its first
cell. Restricting its solution gives $D\in j_O(Q)$. Thus
$n(Q)\wedge P\le j_O(Q)$ for every $Q$, precisely the relative
open-sublocale inequality $n\le j_O\vee o_P$.

An actual $S$ is least for $P$ iff $j_S=r(P)$. Even when equality
fails, the largest observer below $r(P)$ is the fitted part of
$T_P$. A general observer order embedding would not by itself
give the displayed infimum formula. The ability to reserve each
good event is essential.

There is a dual description. Write $C_S$ for the regions on
which all reports of $S$ agree with old reports. Then $S$ is
specified as a least solution of some task iff $S$ has a cover
by its own reports belonging to $C_S$. In that case its defining
tasks are exactly those with $j_O(P)=C_S$. A single countable
menu suffices.

If $j_S=r(P)$ and $T$ is any other observer, the least way to
satisfy $P$ over $T$ is $S\vee T$ and

$$
j_{S\vee T}=j_T\vee o_P.
$$

In particular two tasks having least observers have a joint
least observer, their join. Finite intersection of the tasks
amounts to one common report for them. The infinite case is
different even if all individual tasks have least solutions.

See [TaskLocale](../LocaleLean/Integration/TaskLocale.lean),
`embedding`, `request_labels_iff`, `request_eq_sInf`,
`least_iff_open`, `le_relative_iff`, `logic_le_request`,
`change_base` and `least_joint`. For the description by $C_S$
see `least_iff_charts` and
[TaskObservers](../LocaleLean/Integration/TaskObservers.lean).

## Separate decisions and priority

Write $\Delta A=\downarrow A\cup\downarrow A^c$. Consider requiring
all old events to be decidable separately. In the fitted observer
lattice this forces every event to be observable. Each old
complement must be observable, and every hull event is a countable
union of such complements.

In the frame of nuclei, the exact effect of the same requirements is
the following operation $R$.

$$
\begin{aligned}
 R &= j_O\vee\bigvee_{U\in X}o_{\Delta(JU)},\\
 D\in R(P)&\iff 0\in P\ \land\
 \forall\,0<E\le D,\quad
 \exists V\in X,\quad 0<JV\wedge E\in P .
\end{aligned}
$$

The first line is a statement about joins of nuclei. The second
one uses only the original reports. It permits a first successful
report relative to whatever remains. For a decision $P=\Delta A$
this is the [resolvability test](PRICE_OBSERVERS.md) for adjoining
$A$ as a single positive report. The well-ordered priority
interpretation there allows countable ordinal order types. It
makes no finite stopping-time assertion.

**Proof idea.** The second formula defines a nucleus above $j_O$
solving every old decision. To prove leastness, let $n$ be any
such nucleus. Given $D\in R(P)$ take the greatest old report $JU$
such that $JU\wedge D\in n(P)$. This exists by countable
extraction in the faithful measured hull and absorption of old
covers by $n$. If $E=D\setminus JU$ is nonzero, the second
formula supplies $V$ with $0<JV\wedge E\in P$. Deciding $JU$
on $JV\wedge D$ handles the two pieces. It follows that
$JV\wedge D\in n(P)$, contradicting maximality. This proof
avoids a choice of ordinal ranking.

Two related computations clarify exactly which question is asked.

1. For a task $P$ closed under finite unions, require a decision
   of every event in $P$ separately. The resulting nucleus applied
   **to $P$** gives exactly $R(P)$. In the maximality argument
   decide the additional successful piece itself. For the reverse
   bound, $R(P)$ is fixed by each decision because adding a good
   alternative to any good event preserves goodness.
2. Let $f_i$ be a countable list of events, with overlap allowed.
   Put $P_f=\bigcup_i\downarrow f_i$ and
   $I_f=\bigcup_n\downarrow(\bigvee_{i<n} f_i)$.
   Then
   $$
     \left(j_O\vee\bigvee_i o_{\Delta f_i}\right)(P_f)
       = R(I_f).
   $$
   The upper bound holds because $R(I_f)$ is already fixed by
   each decision. For the lower bound, a piece lying in a finite
   union can be handled by splitting successively at its members.

For a displayed integer $a$ let $f_i=[a=i]$. Every actual
observer deciding all these cells can report $a$. The least such
observer $S_a$ is the same as the least observer for $P_f$.
The nucleus of the separate requests is represented by an
observer iff it equals $j_{S_a}$, equivalently iff

$$
  \forall\,E>0,\quad\exists V,n,\quad
       0<JV\wedge E\le [a<n].
$$

This asks for a nonempty **relative** patch with a finite bound
on each residual event. It is weaker than asking for a cover by
old patches on which $a$ is bounded. The latter immediately gives
the former by intersecting a cover member with $E$.

See [PriorityTasks](../LocaleLean/Integration/PriorityTasks.lean),
`resolution_eq`, and
[LabelDecisions](../LocaleLean/Integration/LabelDecisions.lean),
`decideEach_ideal`, `separate_formula`, `label_le_iff`,
`label_separate_iff` and `separate_representable_iff`.

## Exactly when the embedding preserves joins

The following three statements are equivalent, with no countable
basis hypothesis.

1. For every family of fitted observers,
   $j_{\bigvee_i S_i}=j_O\vee\bigvee_i j_{S_i}$.
   The explicit $j_O$ handles the empty family.
2. $R$ is represented by an observer, which must then be the full
   observer with all events available.
3. For every $E>0$ there exists $0<W\le E$ such that for all
   $A\le W$ there exists $V$ with $A=JV\wedge E$.
   In particular $W$ itself is relatively old-open in $E$.

For (1) to (2), use the least observer for each old decision.
Its nucleus is the corresponding open request. For (2) to (3)
use the task of events containing no nonzero relatively old-open
part of $E$. It fails the priority test on $E$. If it cannot be
solved even by full observation on $E$, there is $0<W\le E$
every nonzero part of which contains such a relatively open
piece. Maximize the relatively open part inside any $A\le W$.
A nonzero remainder would contradict maximality. This also
explains why mere density suffices in this step.

**Why (3) gives arbitrary joins.** Let $n$ dominate $j_O$ and
all $j_{S_i}$. Suppose a task $P$ can be solved on $D$ by the
generated observer but $D\notin n(P)$. As above take the greatest
$JU$ with $D\wedge JU\in n(P)$, put $E=D\setminus JU$, and
choose $W$ by (3). Call a test $T$ acceptable for this proof if

$$
  \forall V,\quad T\wedge JV\wedge D\in n(P)
  \ \Longrightarrow\ T\wedge JV\wedge W=0 .
$$

The top test is acceptable by maximality. Intersecting an
acceptable test with any $A\in S_i$ preserves this property.
Indeed suppose the premise holds after intersection. Choose $L$
with $JL\wedge E=A\wedge JV\wedge W$. The region
$T\wedge JL\wedge D$ is covered by $A\wedge JV$ and $JU$,
both reports in $S_i$. The two pieces belong to $n(P)$, hence
so does this region. Acceptability of $T$ now gives the desired
vanishing on $W$. The tests whose intersection preserves
acceptability form a report family. They thus include the entire
generated observer. Every member of its proposed cover must
miss $W$, a contradiction.

With a countable basis the three conditions are further equivalent to

4. Every nonzero event contains a relatively old-open ambient atom.
5. The join identity holds for increasing sequences.
6. The separate decisions of the cells of every integer observation
   give its actual nucleus. It suffices to test integers of mean
   below any one prescribed $\epsilon>0$.

For (3) to (4), restrict the countable basis to $E$. It is
order-dense below $W$. With no atom there, select a positive
subevent of each nonzero basic piece below $W$ with total mass
less than that of $W$. The remainder contains no such basic
piece, a contradiction. For (4) to (3), take the atom itself.

An integer gives an increasing chain of observers deciding its
first $n$ cells. Adjoining one more decision obeys the finite
change-of-base formula. Hence (5) implies (6). If (4) fails at
$E$, every nonzero relatively basic piece of $E$ contains
arbitrarily small positive subevents. Indeed, if it is not an
atom, a closed subevent inside a proper part lets us split off a
nonzero piece while keeping a nonzero relatively open remainder.
A uniform positive lower mass bound would contradict finiteness
after enough splits.

Using the countable basis, choose a decreasing sequence $U_n$
whose masses sum to less than $\epsilon$, meeting every nonzero
relatively basic piece of $E$ at every stage. To keep this possible
after shrinking, retain arbitrarily small positive pieces of each
such basic event. The first index outside $U_n$ is a label with
tail $U_n$. Its mean is below budget. No nonzero relatively old-open
part of $E$ bounds it. This contradicts (6).

See [FullTasks](../LocaleLean/Integration/FullTasks.lean),
`resolution_representable_iff`, `fullPieces_iff_atoms`,
[ScatteredTasks](../LocaleLean/Integration/ScatteredTasks.lean),
`all_labels_iff`, and
[LogicJoins](../LocaleLean/Integration/LogicJoins.lean),
`joins_iff_fullPieces`, `decision_chain`, `label_chain`,
`chains_iff_fullPieces`.

## The martingale itself detects the difference

For the reversing stake, let $P$ consist of the events supporting
a deadline at every requested accuracy. It is closed under finite
unions by taking the larger deadline at each accuracy. No nonempty
old open belongs to $P$. Thus even the priority test fails at the
top, and the separate decisions of **all** good events still fail
to force $P$ in the frame of nuclei.

For every $\epsilon>0$ a sufficient integer of mean below
$\epsilon$ exists with all its cells in $P$. Take the chain
deciding more and more of its cells. The actual observer at the
join solves $P$, whereas the join of the nuclei fails on $P$.
The problem exposed by this example is a limitation of the
larger frame as a model of acquisition. Every fitted observer
satisfying all these requests really does solve the task.
See [StakeLogic](../LocaleLean/Integration/StakeLogic.lean),
`no_separate`, `cheap_cells` and `logic_gap`.

## Connections and boundaries

* Open sublocales, the order reversal and relative open
  intersections are standard. See Picado and Pultr,
  [*Frames and Locales*](FramesAndLocales.pdf), III.5–6.
  The measured application here takes the frame of lower sets
  of the *events*. Its nuclei should be distinguished from the
  nuclei on the original locale of reports.
* On a countable full-support probability space where $B$ is
  the whole powerset, condition (4) says exactly that every
  nonempty subset has an isolated point in the old topology.
  This is the classical scattered-space condition, discussed
  in the same book, VI.8.1. The quantification over arbitrary
  events and the use of relative openness are essential.
  [Universal binary promotion](ANSWER_TABLES.md) instead needs
  **globally** observable atoms covering the top. For instance
  the convergent sequence with its limit and positive mass at
  every point is scattered, but the limit is not isolated.
* When the old observer already sees all events, condition (3)
  holds even for an atomless probability algebra. This shows
  directly why the countable-basis assumption in the reduction
  to (4) cannot just be deleted.
* The countable-basis-free relationship between (5) and (1)
  is a further question. [Recognition](LOGIC_RECOGNITION.md)
  distinguishes which nuclei represent observers. Preservation of
  meets is characterized in [Universal leastness](UNIVERSAL_LEAST.md).
  The proofs here concern the specific embedding
  defined by relative covers. A comparison with other sites
  or notions of information order would need additional work.
