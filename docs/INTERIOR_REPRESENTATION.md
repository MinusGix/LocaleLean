# Which events can we certify?

Think about two bets on the same alarm. One pays if the alarm stays
quiet forever. The other pays if the available reports can certify
that it will stay quiet forever. In the [coin game](MEASURE_ALGEBRA.md)
the first bet is worth at least half a coin. The second is worth zero.
Give the observer a continuous display of the final alarm price and the
two bets have the same value.

The probability law of the game never changed. What changed was
**which conclusions count as supported by evidence**.

## Three ways to remember the same information

Write $B$ for the Boolean algebra of events, with null differences already
identified. Its probability law $m$ is faithful, meaning that comparable
events of equal mass coincide. Write $\Box A$ for the largest observable
event that guarantees $A$. An event $U$ is *open* if $\Box U=U$.
A *closed* event is the complement of an open one. To refute a closed
event you can present positive evidence for its opposite.

For a single question $A$, the available reports divide the game into
three disjoint regions.

| Region | What the reports certify |
|---|---|
| $\Box A$ | Yes |
| $\partial A=(\Box A\vee\Box(A^c))^c$ | Neither answer |
| $\Box(A^c)$ | No |

The middle region is the **boundary** of the event. In the original coin
game the boundary of quiet forever is *all of quiet forever*. After
requesting the price its boundary is empty. The first statement says
something stronger than “we might have to wait a long time”. There is no
nonzero report guaranteeing quiet, even up to null differences.

Lean proves that each of the following determines the other two.

* **The open events.** Take the greatest open below $A$ to recover $\Box A$.
* **The boundary of every event.** Recover $\Box A=A\wedge(\partial A)^c$.
* **The price of certified success** $c(A)=m(\Box A)$ **for every event**,
  given the original law. The open events are exactly those with
  $c(A)=m(A)$, by faithfulness.

These comparisons also respect refinements. For two interiors on the same
algebra, with all inequalities interpreted event by event,

$$
\Box_1\le\Box_2
\quad\Longleftrightarrow\quad
\partial_2\le\partial_1
\quad\Longleftrightarrow\quad
c_1\le c_2.
$$

This gives a way to compare observers in ordinary betting language. An
observer has at least as many open tests exactly when every bet on
certified success is worth at least as much. This price function need
not be an additive probability law. In the alarm example, the prices of
certifying the two opposite outcomes sum to at most half, although
certifying their disjunction pays one.

The [numerical representation theorem](CERTIFIED_BETS.md) goes further.
It recovers the original law from the certified prices alone and gives
five tests on prices that characterize which boards are possible.

## The representation theorem

Start with a faithful probability algebra $B$ and a candidate interior
operator satisfying

$$
\Box 1=1,\qquad \Box(A\wedge D)=\Box A\wedge\Box D,\qquad
\Box A\le A,\qquad \Box\Box A=\Box A.
$$

By *arises* we mean that some fitted σ-frame of reports with a finite
valuation gives this operator, with $B$ as its **whole** generated
measured Boolean algebra. Allowing unrelated extra events in $B$ would
change the question.

**The operator arises if and only if it passes both tests below.**
They involve just events, order and the operator.

### 1. Every nonzero event contains a nonzero closed piece

Take any event $A\ne 0$. There must be an open $U$ such that

$$
0 < U^c \le A.
$$

In fact this is equivalent to every event being a **countable union**
of closed pieces. It guarantees that the reports generate all of $B$
once we let the observer use Boolean complements and countable joins.

### 2. The open events are fit

Take open reports $A,B_0$ such that $A\nleq B_0$. Set aside $B_0$.
There must be open reports $C,D$ satisfying

$$
A\vee C=1,\qquad D\nleq B_0,\qquad D\wedge C\le B_0.
$$

To read this, put $F=C^c$. The first condition gives a closed piece
$F\le A$. The other two say

$$
0 < D\setminus B_0 \le F.
$$

After setting aside $B_0$, some report still occurs and guarantees the
closed piece. The first test alone gives a piece. The second gives a
way to certify a nonzero part of one in the remaining situation.

### What to call it

The standard term for a Boolean algebra with this operator is an
**interior algebra**, also called an **S4 algebra**. For the complete case,
Bezhanishvili and Raviprakash use **McKinsey–Tarski algebra**. Their
[$T_1$ condition, Definition 6.9](https://arxiv.org/pdf/2306.13715#page=16)
says the closed elements generate by joins. That is the first test here.
The second is the frame condition **fit**, as in
[Picado and Pultr, Chapter V, §1.2](https://pages.jh.edu/rrynasi1/FoundationsOFMath/Literature/Frames%2BLocales/Picado%2BPultr2012Frames%2BLocales.pdf#page=95).
Their formulation uses $C\Rightarrow B_0\nleq B_0$. Our witness $D$
spells this out without assuming implication as a primitive operation.

So a short description is **a probability algebra with an interior
operator**, subject to $T_1$ and fitness of the open frame. In the game
I would call the extra information **the topology of observation**.
An information σ-algebra is closed under taking the opposite answer.
Here we can have positive evidence for one answer alone. The operator
does not specify a clock, the cost of obtaining a report or a particular
sequence of observations.

## Why both tests matter

All three examples use the same fair-coin measure algebra.

| Which events count as open? | Closed pieces generate | Open frame is fit |
|---|---|---|
| Only zero and one | No | Yes |
| Zero and every event containing some initial all-tails cylinder | Yes | No |
| The original open reports modulo null differences | Yes | Yes |

For the middle example let $T_n$ mean the first $n$ tosses are tails.
The $T_n$ decrease and have masses $2^{-n}$. For any nonzero $A$, choose
$n$ so that $m(T_n)<m(A)$. Then $A\setminus T_n$ is nonzero and closed
because its complement contains $T_n$. This proves the first test.

But any two nonzero reports overlap. They contain $T_i$ and $T_j$, so
their intersection contains $T_{\max(i,j)}$. Now take $A=T_1$ and
$B_0=0$. The second test needs disjoint $C,D$ with both nonzero. That is
impossible. Even recovering **every** Boolean event from the reports
does not guarantee that the reports form a fitted random locale.

## How reconstruction works without points

1. Take the fixed events as the σ-frame of reports. They inherit finite
   meets and countable joins. Restrict the law. It stays faithful and has
   the same total mass.
2. A faithful valuation lets us take a greatest member of any nonempty
   family closed under countable joins. Choose candidates with masses
   tending to the supremum and take their union. Adding another candidate
   cannot increase mass, so it cannot change the union. Applying this to
   countable joins from any family proves the countable subcover property.
   Thus the σ-frames here have arbitrary joins as well.
3. To see how the second test gives fittedness, fix a sublocale and take
   the largest report $B_0$ that vanishes on it, using step 2. Suppose
   every open $C$ with $A\vee C=1$ holds everywhere on the sublocale.
   If $A\nleq B_0$, the witness $D$ would vanish there since
   $D\wedge C\le B_0$. That contradicts the choice of $B_0$. Thus
   $A$ vanishes too. This recovers each closed sublocale from its open
   neighbourhoods, which suffices for fittedness. The reverse implication
   uses the congruence identifying reports with identical disjointness
   tests outside $B_0$.
4. Faithfulness and fittedness imply that taking the random quotient
   changes nothing. The first test now gives a Boolean presentation.
   [Full conditioning](CONDITIONING_ITERATION.md) recovers the starting
   algebra by the unique measured isomorphism fixing the reports. Taking
   the greatest observable part of each event recovers the original
   operator exactly.
5. Conversely, any fitted presentation gives a fitted random quotient.
   Its reports satisfy the second test. The pointfree normal form for
   full conditioning writes every event as a countable join of complements
   of old reports, giving the first test.

The theorem works for faithful finite measures as well as probabilities.
Its proof uses classical choice and no sample space. The coin applications
reuse the existing fair-coin model. The two exclusions concern fitted
presentations that generate the given algebra.

## Formalization

* [MeasuredFit](../LocaleLean/Integration/MeasuredFit.lean) proves
  `countable_join`, `separates_of_fitted` and `fitted_of_separates`.
* [InteriorRepresentation](../LocaleLean/Integration/InteriorRepresentation.lean)
  proves `arises_iff`, `arises_iff_random`, `closedDense_iff`,
  `relativeSeparation_iff`, `roundtrip` and `fullEquiv`.
* [ObservationBoundary](../LocaleLean/Integration/ObservationBoundary.lean)
  proves `box_of_boundary`, `box_le_iff_boundary` and `box_le_iff_mass`.
* [InteriorExamples](../LocaleLean/Integration/InteriorExamples.lean)
  proves the two boundary calculations and the independence examples.
  See the [Lean examples](INTEGRATION_API.md#interior-representation).
