# What the probability algebra forgets about a task

Suppose every good patch is allowed as a possible certificate.
A countable collection of such patches might cover with probability
one. Can an observer identify an answer by trying its own tests in
some priority order? There is an exact sublocale obstruction. Its
**mass** detects feasibility, its **emptiness** detects priority
resolution, and its **location** controls the effect of changing
observers.

Throughout, $J:X\to B$ is the presentation of a fitted σ-frame with
a finite law $\mu$ in its Boolean hull. Write $R=\operatorname{Ran}(\mu)$
for the random sublocale and $O(U),K(U)$ for the complementary open
and closed σ-sublocales defined by $U\in X$. When $\mu$ is faithful
$R$ is the whole locale. All sublocale comparisons use inclusion.
The proofs below are checked unless explicitly indicated.

## From an event to a sublocale and back

The [carrier](IDEAL_PROMOTION.md#the-carrier-of-an-event) $C_D$ of $D\in B$
identifies exactly those tests agreeing on $D$. The event $\pi Z$ of
a σ-sublocale $Z$ is the Boolean complement of the class of $Z$ in
the dual quotient defining the hull. The central adjunction is

$$
 C_D\le Z\quad\Longleftrightarrow\quad D\le\pi Z,\qquad
 \pi C_D=D,\qquad m(\pi Z)=\mu^*(Z).
$$

Here $m$ is the faithful law on $B$ and $\mu^*$ the sublocale outer
valuation. Thus $C_D$ is the **least** representative of its event.
For the forward implication, every old open neighbourhood of $Z$
contains both $D$ and $\pi Z$. Taking the infimum of their masses
shows $m(D\vee\pi Z)\le m(\pi Z)$, and faithfulness gives the
inclusion. For the reverse implication use fitness, which expresses
$Z$ as the meet of its open neighbourhoods.

The carrier preserves all joins and $\pi$ preserves all meets.
The latter also preserves countable joins. Some useful special cases
from [EventProjection](../LocaleLean/Integration/EventProjection.lean) are

$$
 C_1=R,\qquad C_{JU}=O(U)\wedge R,\qquad C_{(JU)^c}=K(U)\wedge R,
 \qquad R\le C_D\vee Z\ \Longleftrightarrow\ C_{D^c}\le Z.
$$

Thus $C_{D^c}$ is the least supplement of $C_D$ in $R$.
Complementation needs more. The two carriers may meet in a nonempty
null sublocale even though the events are disjoint. For any disjoint
events this intersection has zero outer mass and carries no probability
valuation (`overlap_null`, `no_law_on_overlap`).

## An obstruction on every restriction

Let $P$ be a nonempty lower set of good events. For background event
$D$ define

$$
  Z_P(D)=\bigwedge_{A\in P} C_{D\wedge A^c},\qquad Z_P=Z_P(1).
$$

The meet is in σ-sublocales. Taking the event of this meet recovers
exactly the part of $D$ left uncovered by good events.

| Capability on $D$ | Necessary and sufficient test |
|---|---|
| Ordinary common local certification | Old $U_i$ cover $D$ and all $JU_i\wedge D$ belong to $P$ |
| Priority resolution | $Z_P(D)=0$ |
| Solvability with full information | $\mu^*(Z_P(D))=0$, equivalently $Z_P(D)$ carries no probability valuation |

Here $0$ for a sublocale means the empty sublocale. The measured
event in the last line is

$$
  \pi Z_P(D)= D\wedge\left(\bigvee_{A\in P} A\right)^c.
$$

For priority resolution write $\rho P$ for the events $D$ such that
every nonzero $E\le D$ has some relatively open $JU\wedge E\ne0$
in $P$. This permits answers after earlier tests have failed. It
does not demand a cover by old reports that each give an answer
without using such negative information. See the
[logic of separate decisions](TASK_LOCALE.md).

The key part of [`resolution_iff_empty`](../LocaleLean/Integration/PriorityObstruction.lean)
can be understood through dense sublocales. Given a nonzero event
$E$, the σ-ideal of opens missing it defines a clear congruence. Its
sublocale is nonempty, lies below $C_E$, and records exactly which
opens vanish on $E$. If no nonempty relatively open part of $E$
is good, then removing any good event preserves these vanishings.
Hence this clear sublocale lies below every $C_{D\wedge A^c}$.
Conversely take a largest old report, in the measured order, vanishing
on the obstruction. If any of $D$ remains outside it, a relatively
open good piece there would enlarge the vanishing report. This
contradicts maximality. A faithful law on the event algebra supplies
the countable extraction needed for maximality.

The equivalence with full solubility follows by applying $\pi$,
using countable extraction and faithfulness. See [`le_event_obstruction`,
`full_iff_null` and `full_iff_no_law`](../LocaleLean/Integration/NullObstructions.lean).
For relative opens and closed regions one can intersect the whole
obstruction with the corresponding sublocale. Replacing $P$ by
$\rho P$ leaves **all** $Z_P(D)$ unchanged. In particular

$$
  \rho P=\rho Q\quad\Longleftrightarrow\quad
  \forall D,\ Z_P(D)=Z_Q(D).
$$

See `obstruction_open`, `obstruction_closed`, `obstruction_resolution`
and `resolution_eq_iff`. A single global obstruction can lose information.

## The full interval over one obstruction

For $Z\le R$ put

$$
  A_Z=\{D\mid C_D\wedge Z=0\},\qquad
  B_Z=\{D\mid Z\le C_{D^c}\}.
$$

Both families are fixed by $\rho$, $A_Z\subseteq B_Z$, and each has
global obstruction $Z$. In fact

$$
  Z_P=Z\quad\Longleftrightarrow\quad
  A_Z\subseteq\rho P\subseteq B_Z.
$$

The right inequality tests $Z\le Z_P$ and the left one tests
$Z_P\le Z$. Thus every sublocale of $R$ occurs, and the priority
closures above it form an interval. See [`avoids`, `outside` and
`obstruction_interval`](../LocaleLean/Integration/ObstructionInterval.lean).
The family $A_Z$ is also the weakest hereditary requirement that
[forces removal of $Z$](LOCAL_ACQUISITION.md), whenever feasible.

For a decision between $D$ and $D^c$ the obstruction is exactly
$C_D\wedge C_{D^c}$. It is empty iff adjoining the single **positive**
test $D$ is a fitted refinement. If it is nonempty the two interval
endpoints there disagree already on $D$. Therefore all the intervals
are singletons iff all positive extensions are fitted. Testing this
only on null obstructions suffices. See
[DecisionCarriers](../LocaleLean/Integration/DecisionCarriers.lean)
and `unique_null_iff` in [DetectNull](../LocaleLean/Integration/DetectNull.lean).

## Countable detection can work in two different ways

**Detect a null sublocale with a rare decision.** Assume a countable
basis. For every null $Z\le R$ and every $\varepsilon>0$,

$$
 Z=\bigvee_{m(D)<\varepsilon}
       \bigl(Z\wedge C_D\wedge C_{D^c}\bigr).
$$

This is `join_decisions` in [DetectNull](../LocaleLean/Integration/DetectNull.lean).
First detect a nonempty null sublocale by a single decision. One finds
a nonzero event on which a countable label has no relatively open part
bounded by any finite prefix. Split the late labels so that both sides
meet every relevant basic report. The split can avoid a first large cell,
keeping one side rare. Then apply the same argument to the part outside
any proposed open upper bound. This proves the join formula without
distributing a meet across an arbitrary join in the sublocale lattice.

**Detect a contact by a closed subevent.** For any $Z\le R$ the
interval is a singleton iff for every $D$,

$$
 C_D\wedge Z\ne 0\quad\Longrightarrow\quad
 \exists F\le D,\quad F=(JU)^c\text{ for some }U,\quad C_F\wedge Z\ne0.
$$

The corresponding intersections with closed subevents then join to
$C_D\wedge Z$. See [`unique_iff_closed` and `closedDetection_iff_join`](../LocaleLean/Integration/GDeltaObstruction.lean).
For a regular countably based observer this holds for every relative
$G_\delta$ in $R$. A useful intermediate result is that inside any
event one can choose an old closed subevent of almost the same mass
preserving a given countable list of relative density conditions.
The argument reserves positive parts of the required intersections
during approximation. See [`closed_preserving_for`](../LocaleLean/Integration/ClosedApproximation.lean).
The [ideal version](../LocaleLean/Integration/IdealObstruction.lean)
can also require the subevent to answer countably many locally
available ideal questions at once.

Consequently no nonempty relative $G_\delta$ can lie in a decision
overlap on this base. This is consistent with the join formula.
A nonempty null $G_\delta$ is reconstructed there from pieces
**none of which contains a nonempty relative $G_\delta$**.
For open deadlines there is a sharper result about even
[uncountable intersections](DEADLINE_OBSTRUCTION.md).

## When do acquisitions preserve joins of task nuclei?

The following are equivalent without a countable basis.

* For every family of fitted refinements, the task nucleus of their
  join is the join of their task nuclei in the interval above $j_J$.
* Every nonzero event contains a nonempty relatively open part on
  which all subevents are relatively open in the original event.
* $R$ has no nonempty null σ-sublocale.
* Every nonempty σ-sublocale of $R$ admits a probability valuation.
* $C$ and $\pi$ restrict to an order isomorphism between the event
  algebra and the σ-sublocales below $R$.
* Every σ-sublocale below $R$ has a complement relative to $R$.

See [`joins_iff_no_null` and `FullPieces.carrierIso`](../LocaleLean/Integration/NullObstructions.lean)
and [the task-nucleus characterization](TASK_LOCALE.md).
With a countable basis it also suffices to test all positive extensions
of mass below any one positive bound (`all_positive_iff`), or uniqueness
of the interval over every null sublocale (`unique_null_iff_fullPieces`).
These statements concern a law and the random sublocale it determines.
Removing the restriction to $R$ for an arbitrary unfaithful law would
change the claims.
