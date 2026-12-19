# Observers, answers and information acquisition

Can I answer the next question? Can I make a report **now** that will
let me answer any later question? If that requires further observation,
is there a least change that suffices?

The [reversing stake](LOCAL_CONVERGENCE.md) separates all three.
Its bounded martingale has a continuous limit. Every requested
accuracy has an old local certificate. No nonempty old report works
for all accuracies. Further observation solves the task, but every
new test can be omitted by some solution. In fact there is no minimal
solution, even with an arbitrarily small positive budget for the
expected integer label.

## Main results of this investigation

| Question | Checked answer |
|---|---|
| When do the two quantifier orders coincide? | [Answer tables](ANSWER_TABLES.md) gives the exact frame formula. For mutually exclusive answers, observable atoms of the joint answer algebra must cover. For universal binary promotion a single sequence of old covers tests whether observable atoms of the whole event algebra cover. |
| When does empty divergence give a deadline? | [One-jump bets](MARTINGALE_OBSERVERS.md) have empty divergence. A deadline below the jump size exists exactly when eventual payment is decidable. |
| What do finite observations contribute? | [One bounded continuous payoff](MARTINGALE_OBSERVERS.md#one-martingale-tests-promotion) per generating filtration tests local compactness. Changing the filtration reprices the payoff. |
| What if answers are deadlines? | [Certification](CERTIFICATION.md) gives an eventual schedule criterion. Under a countable basis, promotion for all increasing covers is equivalent to covering by reports way below the top. |
| Is there a weakest refinement? | [The observer lattice](OBSERVER_LATTICE.md) computes the forced reports from their restrictions to good events. Two applications of an order operator give the largest forced part of each good event. Coverage and separation on those parts are necessary and sufficient. |
| Which observers can a task specify? | Exactly the fitted observers covered by reports on which every new test agrees with some old one. One question with countably many answers suffices. Every feasible hereditary event task can be solved with one bounded price. There need be no least such display. |
| What can a single positive test achieve? | [Price observers](PRICE_OBSERVERS.md) distinguishes resolvability of the event, local closedness of the event and local closedness of its complement. These control fitness, generation by prices over a regular base and specification by a task respectively. |
| What can replace leastness? | [Minimal observers](MINIMAL_OBSERVERS.md) constructs two incomparable minimal solutions. [The order of solutions](SOLUTION_ORDER.md) gives a class with no minimal solution and the exact cofinal behaviour of eventual domination on $\mathbb N^\mathbb N$. |
| How do tasks compare? | [The task space](TASK_LOCALE.md) computes all implications between feasible tasks by relative old covers. Binary menus recover the observer order. A least observer exists exactly when the open request is represented. |
| What happens in the limit of acquisition? | Observer joins agree with joins of task nuclei precisely when every nonzero event has a relatively old-open piece on which every subevent is relatively old-open. With a countable basis it suffices to test chains of decisions. The reversing stake itself detects failure. |
| How do observation maps compose? | [Conditioning in stages](CONDITIONING_STAGES.md) constructs conditional expectation, simultaneous conditional laws and tower identities without filtration assumptions. It characterizes when maps preserve the event algebra and when two presentations give the same observer. |

### Further checked results

* [Increasing covers and ideals](IDEAL_PROMOTION.md) distinguishes promotion on the whole observer from promotion relative to every event.
* [Binary minima](BINARY_OBSERVERS.md) describes all minimal solutions of one two-answer task. [Universal leastness](UNIVERSAL_LEAST.md) characterizes observers for which all feasible tasks have least solutions.
* [Recognition](LOGIC_RECOGNITION.md) gives intrinsic tests for which task nuclei arise from observers.
* [Prices and decisions](PRICE_SOLUTIONS.md) and [certificate cost](CERTIFICATE_COST.md) distinguish the information generated from the expected value of a sufficient answer.
* [Priority obstructions](PRIORITY_OBSTRUCTIONS.md), [localized acquisition](LOCAL_ACQUISITION.md) and [deadline obstructions](DEADLINE_OBSTRUCTION.md) identify what every successful observer must remove and how much extra removal is unavoidable.

“Checked” refers to Lean declarations in this repository. The
discussion below distinguishes these from interpretations on paper,
comparisons with established mathematics and prospective targets.

## What was already established

The following is the baseline at `64b18c4`. Maps act on opens, in the
inverse-image direction. “Finite” refers to total mass unless it
qualifies a partition or list. Faithfulness means comparable opens of
equal mass coincide.

| Checked result | Scope and boundary |
|---|---|
| [Random quotient and Boolean presentation](MEASURE_ALGEBRA.md) | On a finite fitted base, Ran identifies two opens precisely when both have the mass of their meet. It recovers the marked classes. The full refinement is uniquely isomorphic over the reports to any faithful measured Boolean σ-frame they generate. For finite Borel measures on fitted opens this gives the classical measure algebra, also after Ran or intermediate price requests. See `Presentation.eq_iff`, `comparison_bijective`, `comparison_unique`, `borelEquiv`, `ranEquivMarked`, `afterPrices`. |
| [Interiors and maps](INTERIOR_REPRESENTATION.md) | A faithful finite Boolean event algebra with a finite-meet interior arises exactly under closed order density and relative separation of the fixed opens (`arises_iff`, `arises_iff_random`). The fixed events recover the random reports. A measured map $k$ respects them iff $kI\le Jk$ (`mapsTo_iff`). Measured report maps extend uniquely under the presentation hypotheses (`extend_map`). The boundary function and the certified masses each recover the order on interiors for a fixed law. |
| [Certified bets](CERTIFIED_BETS.md) and [Dutch books](DUTCH_BOOKS.md) | The first three price tests reconstruct an interior on event classes. Coverage and separation give the fitted representation (`numerical_iff`). Decreasing approximations recover the unique dominating probability from certified prices (`greatest_limit`, `unique_dominating`, `certified_iff`). Matched-trade defense, discount coverage and adaptive resale together characterize representation (`game_iff`). For a full-price event advance commitment tests its complement (`committed_iff`). |
| [Specified continuous prices](CONTINUOUS_CONDITIONING.md) | Any family of signed L¹ classes on a finite fitted base generates a faithful fitted refinement. A fitted faithful measured comparison realizing those versions receives a unique measured map extending the old tests, forcing the readouts (`factors`, `forces_readout`). For one old indicator this is exactly adjoining its complement. Small overlap implies determination of dominated valuations. For bounded probabilities the calibration theorem uses a determining target. |
| [Conditional law on opens](../LocaleLean/Integration/ConditionalLaw.lean) | A finite faithful fitted report base with a generating increasing filtration of finite positive cells supplies the densities for a measured observation map. No analogous filtration is needed on the experiment. All open-event probabilities are continuous on one refinement, bounded, modular, calibrated, monotone and continuous from below on strict lower cuts. They are independent of the generating filtration. See also [`factors_of_calibrated` and `map_prob`](../LocaleLean/Integration/ConditioningCalibration.lean). This gives no family of point-indexed fibre measures. |
| [Iteration and partial requests](CONDITIONING_ITERATION.md) | All open-event prices force exactly the decisions of old opens. These suffice for every old signed class. The full step is faithful Boolean, has a countable closed normal form and stabilizes in one round. The first step is invertible iff the base is faithful Boolean. `insert_iso` identifies adding one old indicator with a sequential step. Local alarms embed the inclusion order of subsets of the naturals on the same fair-coin algebra. |
| [Finite and limiting observations](MARTINGALES.md) | Finite partitions give contractive projections and both tower identities (`Refines.fine_coarse`, `Refines.coarse_fine`). Increasing filtrations give an L¹ projection (`tendsto_condExp`). Uniform integrability gives L¹ martingale convergence. An L¹ bound alone gives an integrable almost sure limit and null divergence under the finite fitted hypotheses. Double-or-nothing separates the two conclusions. |
| [Almost sure laws](ALMOST_SURE_LAWS.md) | Full open searches on Ran give witnesses, with first success for clopens. This applies to word recurrence. Frequency revisits coexist with dense null persistent deviations. For countably many decreasing open tails on a finite fitted base, null persistent failure is equivalent to arbitrarily small common exceptional opens and to local deadlines via a bounded price (`null_iff_off`, `null_iff_deadlines`). Countably many L¹-bounded martingales can share a cover and continuous versions. Any preselected countable price family on random coins still misses some alarm, and displaying a limiting bit can leave dense divergence. |
| [Local convergence](LOCAL_CONVERGENCE.md) | For an L¹-bounded martingale and a measured map between finite fitted bases with faithful target, row-wise local Cauchy bounds characterize local convergence to a continuous version (`locally_cauchy_iff`). Common bounds give uniform convergence on those same patches (`cover_cauchy_iff`). Empty persistent failure can miss even one local deadline for general tails. The reversing stake has row-wise bounds and no uniform patch. Finitely many arbitrary bits fail, one cheap integer suffices. |


## Four complementary approaches

### 1. A Boolean algebra with an interior

This is a good model for **what can be asserted now** while keeping
the event algebra fixed. The right adjoint to inclusion of reports
gives the largest certifying region. It can be recovered from
certified masses or from which binary tasks can be solved. It
forgets the procedure for obtaining a certificate. Regularity of
the report space matters if only continuous prices are admissible.

Two paper observations help delimit this model.

* For unrestricted interiors on a complete Boolean algebra, intersect
  the fixed subframes for meets and generate from unions for joins.
  A pointwise meet of two operators can fail idempotence. On three
  states use the partitions $12|3$ and $1|23$. The pointwise meet
  sends $\{1,2\}$ to $\{1\}$ and a second application to $\varnothing$.
  With the fitted representation requirement and a fixed old base,
  the [checked lattice](OBSERVER_LATTICE.md) takes the largest fitted
  part of the intersection. In general the intersection need not be
  fitted.
* Ordinary sub-σ-algebras give complemented families of reports. If
  they also generate the entire Boolean algebra they must already be
  full. In a finite Boolean algebra closed density forces each atom
  to be closed. Finite unions and complements then make every event
  observable. To model a genuinely partial finite experiment one
  should allow the available Boolean algebra itself to vary.

### 2. A task as a hereditary family of events

This keeps the quantifiers explicit. It handles menus with overlap,
separate requests at every precision, and answer types of arbitrary
size. The same reports can support different answers on different
patches. The distinction between closure under finite unions and
closure under countable unions is crucial for deadlines. Closing the
good regions under arbitrary joins at the outset would erase many
of the phenomena under investigation.

The [trace theorem](OBSERVER_LATTICE.md) computes everything forced
by this interpretation, even for reports beyond continuous prices.
Its main limitation is that the validity of an answer is fixed in
advance in the event algebra. A requirement that answers agree on
overlaps, that a witness be found effectively, or that a particular
protocol produce it changes the problem. A presheaf of witnesses
and a gluing requirement are natural alternatives for these cases.

### 3. Localization on the frame of tasks

A nucleus stores what can be solved **relative to every event**.
This makes implication and change of base simple. Even a feasible
task without a weakest observer has a least open request in this
larger setting. On the other hand, accumulating decisions in this
frame can be strictly weaker than actually acquiring them. The
[criterion for arbitrary joins](TASK_LOCALE.md) and the martingale
counterexample locate a precise boundary of this approach.

### 4. Measured maps, partitions and policies

A measured map on opens $b:X\to Y$ models an observation of a
possibly larger experiment. The induced map on Boolean hulls
distinguishes the enlargement of the event algebra from a change
in the positive reports on one algebra. [Conditioning in stages](CONDITIONING_STAGES.md)
characterizes when the fixed-algebra model suffices. Blackwell
comparison of statistical experiments would allow randomization
and quantify over decision problems with losses. The present
observer order directly compares the available tests.

The [decision memory work in Rati](../../Rati/docs/DECISION_MEMORY.md)
compares stored partitions with later evidence held separately.
Our checked [coarsest partition criterion](ANSWER_TABLES.md#coarsest-descriptions-and-the-connection-to-decision-memory)
extends part of that question to measured events and multiple
permitted answers. The observer order compares all tests after
acquisition. If a later observation gives the left bit, storing
the right bit or storing parity leads to the same joint information,
even though the stored partitions are incomparable. Minimum
encoding size, expected output and least information are distinct
optimization problems.

## What remains difficult

1. **How far does countable detection extend?** With the
   [recognition theorem](LOGIC_RECOGNITION.md) in hand, decide whether
   countable chains detect every failure of join preservation without
   the basis assumption.
2. **Which tasks beyond exact answers have canonical solutions?**
   The patch test is exact. Seek a classification by structure of
   the questions that implies coverage and separation, or predicts
   the minimal solutions when the test fails. In particular, how
   far do the results on clopen deadlines extend to open alarms?
3. **Can an observation be used effectively?** A small expected
   integer label does not bound the cost of recognizing the integer,
   retrieving a witness or implementing an observation strategy.
   Start with the numerical cost of certificates and then add
   compatibility with finite observations. Separate stored memory
   from subsequent reports as in Rati.
4. **What does convergence make available?** For a prescribed
   continuous price, characterize when there is a least extension
   of the finite tests giving global uniform convergence. Compare
   leastness under the local comparison. For stationary processes compare
   an open return witness with a bound on all later time averages.
   For mixtures of singular laws compare displaying a limiting
   posterior, certifying its accuracy and obtaining a common
   deadline cover. Check that the proposed violations really are
   old opens before applying the deadline theory.
5. **Which arguments are constructive?** Provided countable covers
   and supplied local choices suffice for several forward arguments.
   The proofs in this library also use classical selection of
   representatives, countable extraction from arbitrary families,
   and decisions of negative predicates. One can ask for internal
   witnesses in place of the external answer tables. An arbitrary
   σ-frame need not supply the joins or meets in that table formula.

## Literature and status

The following texts were consulted in the repository.

* [Simpson, *Measure, Randomness and Sublocales*](mrs.pdf),
  Definition 2.12, Propositions 2.13 and 3.11, Proposition 4.2,
  Definition 4.3 and Theorem 1 for countable subcovers, pullback,
  fitness and outer measure.
* [Picado and Pultr, *Frames and Locales*](FramesAndLocales.pdf),
  III.5–6 for nuclei and open sublocales, V.4–6 for distributivity,
  complete approximation and fit subframes, VI.8.1 for scattered
  spaces, VII.2 and VII.5–8 for regularity and approximation, XIII.2.8 for extremal disconnectedness, and
  XIV.6 for cozero elements. The promotion statements here specify
  both the class of covers and the order of the quantifiers.
* [Madden, *κ-frames*](kframesm.pdf), §5, especially pp. 119–120.
  Compare the general congruence construction and iteration for
  Boolean reflection with the measured one-step theorem.
* [Manuell, *Congruence frames of frames and κ-frames*](manuell_congruence_frames.pdf),
  §1.7, Lemma 2.17, Corollaries 2.18, 2.52 and 2.53, and Lemmas 4.17–18.
  These clarify cozeros, decomposition into principal congruences,
  the order reversal for sublocales, and the role of hereditary
  Lindelöfness.
* [Gutiérrez García, Kubiak and Picado, *Perfectness in locales*](p1633.pdf),
  Remarks 4.5(2), for interpolation and cozero tests.

The order of fitted observers, binary recovery, task implication,
the two-pass test, the order of solutions, the join criterion
and the martingale applications are results of this development.
Their historical novelty has not been established. Further comparisons
include weak distributivity of measure algebras, resolvable sets
and the difference hierarchy, sites for cover semantics, simple
extensions of topologies, [MT-algebras](https://arxiv.org/abs/2306.13715)
and [canonical disintegration](https://arxiv.org/abs/2010.00681).
The last two papers were unavailable for direct review here.

## Verification

Run `lake build` followed by `lake env lean scripts/CheckAxioms.lean`.
The audit checks all project modules including auxiliary declarations
outside the main namespace. It permits `propext`, `Classical.choice`
and `Quot.sound`. These are classical pointfree results. A small
dependency list by itself gives no algorithm for extracting reports.

The [foundational changes](../FEATURE_TRACKER.md#independent-proof-gap-lane)
include new proofs for pullback and cozeros. Two earlier approximation
statements were false on the three-element chain. Restriction now
requires a complemented element, an exact criterion when it must
preserve all the indicated approximations. The frame predicate for
hereditary Lindelöfness now lives in the `Frame` namespace to avoid
the homonymous topological predicate in mathlib.
