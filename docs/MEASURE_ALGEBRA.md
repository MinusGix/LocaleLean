# What does the measure algebra forget?

Consider an alarm that might ring at any time. A ring settles the
question “will it ever ring?” If the room is still quiet, how long
should we wait before announcing “quiet forever”?

The usual measure algebra can tell us the chance of quiet forever.
It can also tell us the chance after every finite report, provided
we tell it which events are those reports. The extra question here
is **which events can the observer certify?**

In the [coin game](CONTINUOUS_CONDITIONING.md), write $Q$ for quiet
forever. Even after we ignore all null differences, the following three
statements hold in one and the same algebra.

| Question | Answer |
|---|---|
| How likely is $Q$? | At least $1/2$. |
| How much of $Q$ can the original open reports certify? | None. Even the largest such event is zero. |
| How much can they certify with a continuous display of the final alarm price? | All of $Q$. The price is below half exactly on $Q$. |

The new display changes what counts as evidence. It gives no new way to
predict the future from a finite string of tosses.

## Two steps with different effects

Take a finite Borel measure $m$ on a space $X$ whose opens form a fitted
σ-frame. Regular second-countable spaces satisfy the fittedness hypothesis.
A σ-frame has finite intersections and countable unions. Fittedness is the
separation property used here to control the quotient by null differences.

Write $M$ for the measurable sets modulo almost-everywhere equality.
Mark a class in $M$ if it has **some** open representative, allowing a null
difference. Write $P$ for this collection of marked classes.

```text
              identify null differences         decide all opens
opens of X  ────────────────────────────▶ Ran ──────────────────▶ Full
                                          │                       │
                                          ≅                       ≅
                                          ▼                       ▼
                                  marked classes P  ⊆  measure algebra M
```

1. **Taking Ran identifies tests.** Two opens have the same image precisely
   when the measure of their intersection equals both their measures.
   The random quotient is isomorphic to $P$ with its inherited order and
   mass. If the original law is faithful, comparable tests of equal mass
   already coincide, and we recover the original logic itself.
2. **Full conditioning makes every event decidable.** There is a unique
   σ-frame isomorphism from the [full refinement](CONDITIONING_ITERATION.md)
   to $M$ carrying each old open $U$ to its class $[U]$. It preserves mass,
   countable joins and complements. Even among σ-frame maps with no mass
   condition, the values on old opens force the whole map.

We get the same comparison starting from Ran or after any intermediate
family of signed L¹ price requests. As long as we remember the map from
the old opens, its image tells us which events were marked. Forgetting
that image is the second loss of information.

## One operator records the distinction

For an event $A$, take the largest observable event that guarantees $A$,
allowing a null exception.

$$
I(A) = \max\{B\in P \mid B\le A\}.
$$

Why does a largest one exist? Choose a sequence of candidates whose masses
approach the supremum of all candidate masses. Their countable union is
still a candidate and attains that supremum. Adjoining any other candidate
cannot increase its mass. Faithfulness in the event algebra forces the
union to stay unchanged. This proves maximality against *every* candidate,
using only one countable join.

The operator $I$ is monotone, preserves the top and binary meets, and
satisfies $I(A)\le A$ and $I(I(A))=I(A)$. Its fixed points are precisely
$P$. It acts on classes, so taking the ordinary topological interior of
an arbitrarily chosen representative would be unsafe.

For observable $U,V$, the logical operations in the recovered order are

$$
U\Rightarrow V = I(U^c\vee V), \qquad
\neg U = I(U^c).
$$

Indeed, a report $B$ guarantees the implication exactly when
$B\wedge U\le V$. The largest such report is the observable interior of
the Boolean implication. In particular, if $U$ is the alarm, $U^c=Q$ has
positive mass while $\neg U=0$. After asking for its price, $I(Q)=Q$.
After full conditioning $I$ is the identity everywhere.

There is an exact test for maps too. Write $k:M\to N$ in the direction
of inverse images and let $I,J$ be the two interiors. A measured σ-frame
map $k$ restricts to the observable logics precisely when

$$
k(I(A))\le J(k(A)) \quad\text{for every } A.
$$

This is equivalent to sending marked classes to marked classes. For
faithful report logics the restriction is unique. Conversely, a measured
σ-frame map on the reports extends uniquely to the generated measured
Boolean algebras under the finite fitted hypotheses. Thus keeping the
interior recovers both the observable logic and the criterion for a map
to respect it.

The converse is now proved. [Which events can we certify?](INTERIOR_REPRESENTATION.md)
characterizes exactly which operators arise from fitted random locales.
It also explains how to recover the operator if we know the additional
price $m(I(A))$ for every event $A$.

## Why the operator cannot be read off from mass

Take two equally weighted copies of the coin game, labelled false and true.
Swap the labels exactly on $Q$. This is a measurable involution. It
preserves mass because it just permutes the two copies above each stream.
The formalization uses the sum of the two laws, of total mass two.

The test “label is true” is open. Pull it back along the swap and look
on the false copy. There it says exactly “quiet forever”. An open
representative up to null sets for the pulled-back test would restrict
to one for $Q$, which we proved impossible.

So a symmetry of the measured Boolean algebra moves a marked class
outside the marking. No rule intrinsic to that algebra and invariant
under its symmetries can single out the original marking in general.

There are many choices even on the undoubled coin game. Give the observer
continuous prices for exactly the local alarms indexed by $S\subseteq\mathbb N$.
Each alarm lives in its own region, according to when the
first head arrives. In the **same** fair-coin algebra, the complement of
alarm $i$ is marked exactly when $i\in S$, and

$$
I_S \le I_T \quad\Longleftrightarrow\quad S\subseteq T.
$$

The order on operators is pointwise. Every choice has the same full
refinement, with identical images for all the original reports. This
distinguishes the logics over those reports. It leaves open which ones
are abstractly isomorphic after relabelling.

## How the comparison is proved

The pointfree part starts with a finite valuation on a fitted σ-frame
and a measured map into a faithful finite Boolean σ-frame generated by
the images under complements and countable joins. The full refinement
itself is such a presentation, so this statement also applies when we
have no model by ordinary sets.

The [factorization theorem](CONTINUOUS_CONDITIONING.md) supplies the map
out of the full refinement because every old test is decidable in the
target. Faithfulness of the full refinement gives injectivity. Its image
contains the generators and is closed under complements and countable
joins, giving surjectivity. The [normal form](CONDITIONING_ITERATION.md)
writes each refined test as a countable union of complements of old ones.
This proves uniqueness.

For the classical comparison we construct $M$ using a mathlib finite
measure, check that equality of classes is exactly almost-everywhere
equality of sets, and use Borel generation by opens. Transporting the
normal form back across the comparison also proves that every Borel
event agrees almost everywhere with a countable union of closed sets.

The abstract proofs use classical choice and no spatial points. The
Borel instance and the concrete label swap use ordinary measurable sets.
There is no assumption that every pointfree valuation comes from a space
of outcomes.

## Lean results

| Source | Main declarations |
|---|---|
| [BooleanPresentation](../LocaleLean/Integration/BooleanPresentation.lean) | `fullPresentation`, `eq_iff`, `comparison_bijective`, `comparison_unique`, `extend_map` |
| [MeasureAlgebra](../LocaleLean/Integration/MeasureAlgebra.lean) | `classOf_eq_iff`, `borelPresentation` |
| [MeasureAlgebraComparison](../LocaleLean/Integration/MeasureAlgebraComparison.lean) | `borelEquiv`, `ranEquivMarked`, `fromRandom`, `afterPrices`, `ae_countable_closed` |
| [MarkedOpens](../LocaleLean/Integration/MarkedOpens.lean) | `recover`, `recover_random`, `measured_lift_iff` |
| [ObservationInterior](../LocaleLean/Integration/ObservationInterior.lean) | `exists_interior`, `interior_implication`, `mapsTo_iff`, `full_interior` |
| [MeasureAlgebraSymmetry](../LocaleLean/Integration/MeasureAlgebraSymmetry.lean) | `Labels.swap`, `Labels.loses_open` |
| [CantorMeasureAlgebra](../LocaleLean/Integration/CantorMeasureAlgebra.lean) | `quiet_interior`, `quiet_mass`, `quiet_after_price`, `symmetry_moves_open`, `interior_order`, `complete_old` |

See the [Lean examples](INTEGRATION_API.md#measure-algebra).
