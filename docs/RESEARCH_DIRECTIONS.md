# Which logical distinctions survive probability?

The [continuous conditioning theorem](CONTINUOUS_CONDITIONING.md) gives
a starting example. A new open can change what we can certify while leaving
the old reports sufficient to determine every valuation bounded by the
new law. This suggests looking for pairs of constructions which agree
in probability but disagree as spaces of tests.

The two priorities are [almost sure laws](ALMOST_SURE_LAWS.md) and
[the internal structure of probability zero](PROBABILITY_ZERO.md).
The [change of law theorem](CHANGE_OF_LAW.md) connects the latter to
signed integration. The following questions distinguish checked results,
paper arguments and future targets. They concern the scope of this
library. No claim of priority is intended.

## A path through the results

Start with the [strong law](COIN_FREQUENCIES.md). On the random
fair-coin locale there is always a later observation as close to one
half as you like. There is also a dense null part seeing errors of
more than one quarter arbitrarily late. This is a good first test of
the difference between finding evidence and certifying a deadline.

Next try the [reversing stake](LOCAL_CONVERGENCE.md). Even with empty
divergence and a continuous limit, the precision you request can change
which reports suffice. Finitely many extra bits cannot supply a single
cover for all precisions. An integer of arbitrarily small mean can.

The [observer research map](OBSERVERS.md) asks what every solution
must reveal. For decreasing open violations there is an
[exact test for a least fitted refinement](CERTIFICATION.md). If a
countably based faithful observer already has deadlines separately,
a least refinement for a common cover exists exactly when the original
observer already has such a cover. For clopen alarms when promotion
fails, the [order of solving observers](SOLUTION_ORDER.md) towards
weaker solutions has the cofinal type of eventual domination. This
applies to the reversing stake by inspecting one jump at a time.

Then ask what can be done with the strong law's exception.

* [One extra report](ALMOST_SURE_LAWS.md#one-integer-can-select-deadlines-for-all-accuracies)
  supplies local deadlines. Its mean can be as small as desired.
* [Exact exceptions](EXACT_EXCEPTIONS.md) asks which regions can be
  removed without losing anything else. Some null parts cannot be
  isolated exactly even though they can be covered for arbitrarily
  little.
* [Tests at zero](COUNTABLE_TESTS.md) uses a second example where the
  exception has no law of its own. One can still imitate prices from
  inside it on any announced countable list of ambient clopens. A
  further bet on a waiting time exposes the failure of countable
  additivity.

The first two experiments change what can be observed. The third
keeps the ambient questions fixed and varies how the reports approach
a null region. These are different operations even when they use the
same probability law.

## Where the examples lead

| Question | Checked result | Next test |
|---|---|---|
| Which almost sure laws become exact on Ran? | [Every finite word](ALMOST_SURE_LAWS.md#every-word-arbitrarily-late) has a next occurrence. Empirical frequencies revisit the bias arbitrarily late. | Recurrence and time averages for stationary processes. |
| What makes convergence local? | [One bounded price](ALMOST_SURE_LAWS.md#countably-many-martingales-on-one-cover) gives a common clopen cover, continuous limits and deadlines for a countable family of L¹-bounded martingales. | [A one-jump bet](MARTINGALE_OBSERVERS.md) has empty divergence and no deadline even at accuracy ½. Which finite observations make a specified price converge uniformly? |
| Which exceptions survive observation? | [Dense null oscillations](ALMOST_SURE_LAWS.md#revealing-the-limit-can-leave-dense-divergence) can survive any preselected countable family of prices and even revelation of the limiting bit. | Characterize what survives a fixed family of finite-valued observations. |
| Can we isolate one exception? | [A finite-cost game, one bounded observation and summably rare clopen errors](EXACT_EXCEPTIONS.md) isolate exactly the null $G_\delta$ sublocales under the stated hypotheses. | Characterize exact divergence regions of bounded martingales. Which null $G_\delta$ regions qualify? |
| What does zero remember? | [The null order reconstructs the sublocale lattice](NULL_RECONSTRUCTION.md) on random coins. A mass-preserving symmetry can move an open outside the opens. | Does [shift invariance](SHIFT_RECONSTRUCTION.md) force equality of regular presentations at arbitrary weight? |
| What can it mean to condition on zero? | [Limiting clopen prices](LIMITING_PRICES.md) are governed by which opens still have positive mass in every report. In the dense example any ambient law can be imitated, yet some cheap open bet must oscillate. | Restrict the rate, symmetry or information available to the observation protocol. |
| Can a countable list of questions detect every failure of coherence? | [Convergence on every clopen](COUNTABLE_TESTS.md) forces a law. At the dense exception every preselected countable list admits imitations of arbitrary finite prices. | Restrict which bets can be settled or which sequences of reports can be chosen. |
| How do incompatible priors meet? | [All interior coin biases](COIN_FREQUENCIES.md) share a dense random part strictly larger than the smallest dense sublocale. | The [reverse powerset embedding](COIN_FREQUENCIES.md#one-test-for-each-missing-bias) distinguishes every family. Which stationary families admit the same separation? |
| What is independence doing? | [The diagonal](JOINT_RANDOMNESS.md) survives on the product of random streams, carries the copied law and disappears on the joint random quotient for independence. The first disagreement then has a decidable parity. | Compare noisy matching with exact matching. Which predicates on a waiting time become decidable? |

The first useful distinction is between an almost sure *open* and an
almost sure *eventual bound*. The next is between the existence of a
limit and an available certificate of convergence. The third asks what
an exception can still do after its mass is known to be zero.

## 1. What does deciding the old opens do to the new ones?

**Proved.** [One full round suffices](CONDITIONING_ITERATION.md).
For a finite valuation on a fitted base the full refinement is faithful
and Boolean. Every test is a countable union of complements of old reports.
The second step has a measure-preserving inverse. The starting law need
not be faithful or have a generating filtration.

**Also proved.** Partial refinements of the random coin space contain a
copy of the inclusion order of all subsets of ℕ. Requesting the local
alarms in sequence gives a strict hierarchy inside the first full round.
The key distinction is that an unrequested alarm in an untouched region
still has no open complement there.

**Classical comparison proved.** For finite Borel measures on fitted
opens, [the full refinement is the measure algebra](MEASURE_ALGEBRA.md).
An interior operator on events recovers the observable logic modulo
null differences. On two copies of the fair-coin game a mass-preserving
symmetry moves an observable event outside that logic. Even on one copy,
the order of interiors contains the powerset order above.

**Representation proved.** [Two intrinsic tests](INTERIOR_REPRESENTATION.md)
characterize the interiors that arise from fitted random locales.
Closed events must generate by joins and the open frame must be fit.
Both tests are necessary on the same fair-coin algebra. This raises a
further question about partial refinements. Which of the representable
interiors above a given one can be obtained by asking for continuous
versions of a family of signed prices on the original base?

**Numerical characterization proved.** [Five price tests](CERTIFIED_BETS.md)
reconstruct the logic from bets. Even the ordinary law can be recovered
from certified prices alone. A related question is how much of the
price board suffices. For example, the finite cylinder bets by themselves
cannot distinguish the original coin reports from full conditioning,
since they already have open complements.

**Betting strategies proved.** [Three games](DUTCH_BOOKS.md) give an
exact operational test. Coverage detects every discount. Fitness lets a
trader hedge a resale after learning the customer's existing position.
Requiring the hedge before that information arrives detects complements
and forces full conditioning if required for every report. This suggests
a question between those extremes. If the customer reveals only a finite
observation of their position, which complements does a winning strategy
require?

**Countability settled.** [No countable collection of signed prices](../LocaleLean/Integration/CountablePrices.lean)
reaches full conditioning on the random fair-coin locale. For every
specified collection there is an old alarm of arbitrarily small price
whose silence has no positive certificate even there. A single bounded
display can nevertheless eliminate any *prescribed* countable family
of null exceptions. On a clopen-generated base, even asking for local
deadlines for all decreasing open tails with **empty** persistent
failure characterizes fullness. See [the proof](../LocaleLean/Integration/LocalDeadlines.lean).

**Finite decisions settled for original opens.** On a faithful fitted
base with finite mass, deciding finitely many old opens preserves the
entire order of original sublocales. A nested sequence can eliminate a
prescribed null part. Its first silent alarm gives a
[discrete report of arbitrarily small mean](PROBABILITY_ZERO.md#rarely-needing-a-large-answer).
What if we permit one binary event from the Boolean measure algebra
that has no open representative on either side? Which old sublocales
can its display eliminate?

### How many displays suffice?

**Paper argument to formalize.** Let $B$ be the fair-coin measure algebra.
Its algebraic π-weight is the least size of a family of nonzero events
such that every positive event contains a member. See
[Fremlin, chapter 51](https://www1.essex.ac.uk/maths/people/Fremlin/chap51.pdf).
The candidate minimum is this cardinal, even for requests restricted to
indicators of original opens.

* With $\kappa$ price displays, finite intersections of prefixes and
  rational price tests have size at most $\max(\aleph_0,\kappa)$.
  Fullness makes them order-dense. The countable case is already excluded.
* Conversely, choose one positive closed piece inside each member of
  a smallest order-dense family by closed generation. They are still
  order-dense. Request the indicators of their open complements. For
  any event, the join of all chosen pieces below it has no positive
  remainder. The faithful countable subcover theorem reduces this join
  to a countable one. This puts every event in the refined reports.

Formalize both directions before attempting any set-theoretic estimate
of this cardinal. Metric density, which suffices for approximation in
mean, gives no such order-density statement.

### Conditioning in stages

**Proved.** [Conditioning in stages](CONDITIONING_STAGES.md)
gives the signed and kernel tower laws without a generating
filtration. The first kernel must price events on the space where
the second kernel is displayed. Determining maps are exactly the
maps inducing isomorphisms on measured Boolean hulls. After such
a map the order of possible future observers is the interval
above its reports. Two successive families of signed price
requests combine into one family over the original law.

### When can answers be combined?

[Observers and certification](OBSERVERS.md) surveys the checked
results. [The task space](TASK_LOCALE.md) gives a way to compare
requests without first choosing a solver. The open request for
a feasible task is the infimum of the task nuclei of its solutions.
[Old traces](OBSERVER_LATTICE.md) determine whether that infimum
comes from a fitted observer. Combining infinitely many requests
creates a second obstruction, already detected by the convergence
deadlines of the reversing stake.

[Recognition of observer nuclei](LOGIC_RECOGNITION.md) gives an
intrinsic description of the image of the observer embedding.
Further questions include closure under joins of increasing
sequences without a basis hypothesis, and how much of this
calculus survives for tasks with compatibility on overlaps.

## 2. Can two mutually singular laws share a random sublocale?

**Proved.** For two different coin biases strictly between zero and
one the intersection of their random sublocales is dense and has
mass zero for each law. The common part of **every** such bias still
strictly contains the smallest dense part of Cantor space. It has no
probability σ-valuation. See [one stream, every bias](COIN_FREQUENCIES.md)
and the [strict inclusion](../LocaleLean/Integration/SharedSurvivors.lean).

The original idea was to forbid all heads on a summable family of
disjoint blocks. The proof uses the overlapping all-tails blocks of
the existing unbounded-section game. A head at the end of a long prefix
prevents a forbidden block from crossing that boundary. This supplies
full relative support on the closed survivor for every law and separates
pieces with different last forbidden blocks.

### How much of the bias is forced?

**Proved.** For $p<r<q$, the common part of the two endpoint laws
forces arbitrarily late visits near $r$. It contains a nonempty part
disjoint from $R_r$. Indeed every family $S$ of interior biases forces
randomness for $r$ exactly when $r\in S$. The [construction](COIN_FREQUENCIES.md#one-test-for-each-missing-bias)
uses a closed restriction with full relative support for every other
bias. [The comparison theorem](COIN_FREQUENCIES.md#why-closed-restrictions-suffice)
applies to arbitrary families of finite laws on Cantor space.

### Can a learner diagnose its own misspecification?

**Proved for interior coin biases.** A dense class suffices to learn the
prices of all binary questions that settle almost surely under the truth.
When the truth is missing, a single open alarm can still be mispriced
by almost one at every stage. A separate test can eventually diagnose
membership almost surely exactly when both sides are countable unions
of relatively closed sets. This distinguishes a single missing bias
from rational forecasts. [Learning with a missing model](MISSPECIFIED_LEARNING.md)
also computes the outer mass of the join of admissible models and shows
where the wrong diagnoses still recur.

**Next question.** Can a single observation chosen independently of
the bias give local convergence deadlines while preserving the whole
family of laws? The current construction uses a different refinement
for each generating law.

### Learning which coin was chosen

Toss a hidden coin to choose the bias, then reveal the stream. Study
where the posterior becomes a decidable zero-or-one price. Compare the
region on which the two hypotheses are logically compatible before and
after the refinement. Keep the mixture law distinct from each component.

For a concrete posterior choose biases $2/3$ and $1/3$ with equal prior
odds. After $H$ heads and $T$ tails the odds are $2^{H-T}$. Every
prefix has extensions giving arbitrarily strong evidence in both
directions. Compare the common random part, the sublocale of persistent
posterior swings and the effect of displaying the limiting posterior.
Nullity by itself gives no equality between these sublocales.
The [sum-law theorem](../LocaleLean/Integration/NullStructure.lean)
gives a starting point for the mixture.

## 3. Two individually random streams and a jointly random pair

**Proved.** On the [product of two random Cantor locales](JOINT_RANDOMNESS.md),
compare independent streams with copying the first stream. Both
experiments have the same fair marginals and the same measured space
of full reports to an observer of the first stream. A second-stream
ticket has constant conditional price in one experiment and an indicator
price in the other. The two joint random sublocales are disjoint.

The diagonal is closed, has independent mass zero and is isomorphic
to the entire random coin locale. Taking the joint random quotient
removes it. For the independent law we obtain the same measured
σ-frame whether we begin with the ordinary Cantor square or with
two separately random locales and take Ran again after the product.

**A consequence for conditioning.** Given $n$ matching tosses, prices
on all bets decided by the first $n$ pairs agree exactly with copying.
Every fixed clopen price on the product tends to its copied value.
On the joint random quotient these numerical prices are unchanged,
but the first disagreement must occur. Its mean waiting time is two.
Its parity becomes clopen and has conditional prices alternating
between $1/3$ and $2/3$. See [the calculation](JOINT_RANDOMNESS.md#why-one-extra-question-changes-the-answer).

**Next tests.** Allow a small number of mismatches, or pass one stream
through a noisy channel before comparing. Determine when the limiting
marginal must stay fair and whether the new parity price still oscillates.
For general couplings ask which graphs of maps can be recovered as
the exact random sublocale of the joint law.

## 4. Where does pointfree reasoning change the question?

Use counterexamples to locate the hypotheses doing the work.

- **Tonelli.** On the unit interval take counting measure on one side
  and length on the other. For the diagonal indicator, integrating the
  singleton sections first gives zero in one order and one in the other.
  The diagonal is closed, and its indicator has a non-open strict positive
  cut. [Pointfree Tonelli](../LocaleLean/Integration/Tonelli.lean)
  accepts lower functions with open strict cuts. Formalize the failed
  input condition and then ask which enlargements retain order exchange.
- **Equality.** Distinguish an empty sublocale, a sublocale of outer
  mass zero, and one removed by passage to a particular Ran. A useful
  test is tracking the same exceptional region along two maps with
  different laws. The [two singular coins](COIN_FREQUENCIES.md) and the
  joint experiment above supply test cases.
- **Continuity.** Compare continuity on the original base, on Ran and
  after adjoining price tests. In the [alarm game](MARTINGALES.md)
  continuity of the final price on the refinement gives no deadline for
  an observer reading finite prefixes. The [signed stake](LOCAL_CONVERGENCE.md)
  separates convergence at each accuracy from uniform convergence on
  a fixed patch, even on the original random space.
- **Foundations.** A pointfree theorem can use classical logic and choice.
  Record where the proofs use choice of representatives, countable
  selections, and ordinary real arithmetic. Ask which statements can be
  expressed using rational inequalities and covers alone.

## 5. What can one do with a probability-zero phenomenon?

[The null-parts theorem](../LocaleLean/Integration/NullPieces.lean)
suggests a program beyond examples of a single dense null region.

* **Reconstruction.** [Lower families closed under existing joins](NULL_RECONSTRUCTION.md)
  recover all sublocales of random coins. Every symmetry extends uniquely
  to the lattice. Even preserving all outer masses allows a symmetry
  that moves the first-bit clopen outside the opens. The
  [family test](ALL_LOGICS.md) characterizes all observable logics
  on the lattice. [Maps of exceptions](NULL_MAPS.md) specify exactly
  the coframe maps, which on the coin are [piecewise changes of
  observations](PIECEWISE_MAPS.md). Can one detect from the order
  which individual symmetries admit a regular presentation on which
  they act by logic automorphisms?
* **Recovering the observed logic.** The [Boolean null sublocales](BOOLEAN_RECONSTRUCTION.md)
  suffice using only compatibility of pairs on the coin. For arbitrary
  fitted σ-frames, the order of all clear congruences with principal
  entries marked recovers the logic. When is the marking redundant?
* **Intervals.** [Zero increments](RELATIVE_NULLS.md) determine every
  interval of the coin, even intervals with no [σ-frame presentation](INTERVALS.md).
  The order of [dense exact exceptions](DENSE_RECONSTRUCTION.md) even
  recovers what was collapsed. The [sharp criterion](UPPER_EXTENSIONS.md)
  for all incoming isomorphisms is absence of whole nonempty boundaries
  in the receiving null base. [Knowing both intervals](BOUNDARY_TWINS.md)
  with prices can still leave the base ambiguous.
* **Internal rarity.** The [lower interval](INTERNAL_RARITY.md) of a
  rare countable meet of regular regions is recoverable from its
  internally rare parts. [Products](NULL_PRODUCTS.md) inside exact
  nulls realize all infinite test sizes up to the continuum. What is
  the least number of whole boundaries required to cover a nonempty
  exact exception?
* **Upper presentations.** The possible sets of ambient decisions
  have an [intrinsic test](UPPER_MARKINGS.md). Every finite list of
  new decisions generates a further marking. A [countable list](MARKING_ORDER.md)
  does so only when a finite sublist suffices. Which uncountable
  families generate a further marking?
* **Disjointness.** [The last-block pieces](COIN_FREQUENCIES.md#how-much-is-left-after-imposing-every-bias)
  distinguish countably many incompatible null regions sharing all
  interior coin biases. Seek an invariant of their intrinsic frames,
  beyond the embedded position, closure and inability to carry a law.
* **Conditioning at zero.** The [general criterion](LIMITING_PRICES.md)
  distinguishes carrying a law, imitating it on all fixed clopens and
  giving convergent prices to every open. Require each report to be
  chosen with a bounded lookahead or by a specified stopping rule.
  Which imitations are still possible? Compare them with the conditional
  law of a specified observation map.
* **Finite and countable coherence.** On a nonempty null part of random
  Cantor space a strictly positive finite price can pass any countable
  list of preannounced covers. Its infimum cost for countable clopen
  partitions of certainty is zero and is never attained. Determine the
  least family of tests detecting every finite pricing. Compare with
  [the Dutch books](DUTCH_BOOKS.md), which specify who chooses each
  contract and when. The [waiting-time argument](COUNTABLE_TESTS.md)
  suggests a second question. When can the distinguishing test be
  chosen effectively from a description of the reports?
* **Actions and risk.** Distinguish zero expected loss, absence of any
  logically compatible bad region and an available certificate of safety.
  In a stopping or infinite-horizon decision problem, specify the
  information and the loss criterion first. The mathematics supplies
  counterexamples to their equivalence. It supplies no obligation to
  prefer one decision criterion.
* **Generality.** [Selection](NULL_CRITERION.md) has an intrinsic
  test and is automatic in the presence of a faithful law on the
  same σ-frame. Below [the sharp threshold](DETECTION_THRESHOLD.md)
  the remaining condition is σ-finiteness and zero price of all
  atoms. For larger logics a [diagram on coin exceptions](COIN_COPIES.md)
  can recover every region even when the global null order is trivial.
  [Diagram recognition](DIAGRAM_RECOGNITION.md) and [classification
  by actions](COPY_ACTIONS.md) recover the measured logic and all its
  maps. How much remains after forgetting the labels of the arrows?
* **Changing observations.** The [survival criterion](SURVIVAL.md)
  describes the possible patterns of disappearance with all prices
  fixed. For faithful regular targets there is a [diagram criterion](DIAGRAM_RECOGNITION.md#survival-with-a-faithful-law).
  [Some patterns](FAITHFUL_OBSTRUCTION.md) cannot occur with **any**
  faithful target law. A family indexed by the continuum permits
  exactly countable sets of disappearances in that class while a fixed
  anchor survives. Does the absence of uncountable failure arrays
  suffice together with the four survival conditions? Which patterns
  force a large basis?

## 6. Integration and real-valued conclusions

The [signed change-of-law criterion](CHANGE_OF_LAW.md) now covers finite
laws without a filtration. Try the σ-finite case by gluing finite
restrictions and check what uniqueness means for locally integrable
classes. The open-cut Hahn decomposition question remains for a single
lower-function density.

For [continuous two-stream games](SIGNED_GAMES.md) compare a fixed bound
on losses with fast decay of the loss tail. Ask how near an optimal
presentation one can get under each constraint. For converse Fubini,
track auxiliary randomness, positivity and the signed cost separately.
A section may be finite almost surely without any neighborhood on
which its average is bounded. The [rare-block example](PROBABILITY_ZERO.md)
is the initial test for any proposed continuity or order-exchange rule.
