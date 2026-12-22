# LocaleLean

Locale theory in Lean 4 and mathlib, following Alex Simpson's *Measure,
Randomness, and Sublocales*, with further work on congruence frames, pointfree
reals, and integration.

## Can every part of space have a volume?

Yes, if parts are sublocales. [Lebesgue measure on every part of
ℝⁿ](docs/EUCLIDEAN_MEASURE.md) extends to a σ-continuous valuation on
all σ-sublocales, invariant under every isometry. It gives each subset
its outer measure. Disjoint sets can still overlap as sublocales, and
the overlap carries exactly the mass that additivity would lose. A
[Vitali set](LocaleLean/Measure/Vitali.lean) has a disjoint translate that
it overlaps in positive measure. Space even splits into infinitely many
[disjoint translates of one set](LocaleLean/Measure/VitaliPartition.lean)
whose sublocales share a part of full measure. The measure is Example 4.7
of Simpson's paper.

That shared part is the random part of space. [A zero-one law](docs/ZERO_ONE.md)
finds it inside every sublocale that is invariant under a dense group of
translations and is not null. More generally, this property of invariant
sublocales is equivalent to ergodicity. The law [needs no points](docs/ZERO_ONE.md#without-points).
On the random coin space, which has none, a region that a shift sends into
itself is null or is the whole space.

The product of two such spaces is where [joinings](docs/JOININGS.md) live. For two ergodic
systems its invariant laws are exactly the joinings, so the systems are disjoint when it has
only one.

## When is information available?

[Observers, answers and information acquisition](docs/OBSERVERS.md)
maps the results and the open problems. A single probability algebra
can support different notions of positive evidence.

- [Local answer tables](docs/ANSWER_TABLES.md) distinguish answering
  one question at a time from making a report that works for every
  later question.
- [The observer lattice](docs/OBSERVER_LATTICE.md) computes the
  reports that all solutions share. A task may have a weakest
  observer, [several minimal ones or none](docs/MINIMAL_OBSERVERS.md).
- [The task space](docs/TASK_LOCALE.md) characterizes implication
  between tasks and when combining observations agrees with combining
  their consequences for all tasks.
- [Prices and decisions](docs/PRICE_OBSERVERS.md) characterize which
  refinements continuous real prices can generate.
- [Conditioning in stages](docs/CONDITIONING_STAGES.md) proves the
  tower laws on different spaces and combines successive requests
  into a single price family.

## What does probability zero leave behind?

On the random fair-coin locale, every finite word occurs again after
any chosen time. The next occurrence gives an actual natural number
locally. The empirical frequency also comes back arbitrarily close to
one half. Yet a dense, nonempty part sees deviations greater than a
quarter arbitrarily late. Its probability is zero.

- [Almost sure laws](docs/ALMOST_SURE_LAWS.md) separates finding a witness,
  eliminating a failure and certifying a deadline. One bounded price gives
  countably many L¹-bounded martingales continuous limits and local
  uniform convergence on the same increasing clopen cover.
- [A single delayed bet](docs/LOCAL_CONVERGENCE.md#a-single-delayed-bet)
  changes balance at most once and has empty divergence. A local
  half-unit deadline would decide whether an alarm ever rings.
- [A continuous limit with no uniform patch](docs/LOCAL_CONVERGENCE.md)
  gives a bounded fair game with empty divergence. A run of heads
  certifies any requested precision. No finite list of extra bits
  supplies one cover for all precisions, yet one integer does.
- [Martingale deadlines and finite tests](docs/MARTINGALE_OBSERVERS.md)
  gives a bounded martingale with empty divergence and no deadline
  at accuracy ½. Another single payoff tests local compactness.
- [When does a task have a weakest observer?](docs/CERTIFICATION.md)
  A test is forced if it agrees with an old report on every closed
  region supporting all deadlines.
- [How much weaker can a solution be?](docs/SOLUTION_ORDER.md)
  Every countable list of solutions for the reversing stake has a
  strictly weaker common solution. A specified feasible schedule of
  jump bounds has a weakest observer.
- [One stream, every bias](docs/COIN_FREQUENCIES.md) shows how mutually
  singular coin laws can share a dense random part. Even the common part
  of **all** interior biases is strictly larger than the smallest dense
  sublocale.
- [One missing bias](docs/COIN_FREQUENCIES.md#visiting-a-frequency-and-being-random-for-its-law)
  gives a different nonempty null region for each interior bias. Each
  revisits every interior frequency, excludes randomness for one bias
  and satisfies randomness for every other interior bias.
- [Learning with a missing model](docs/MISSPECIFIED_LEARNING.md) asks
  when a learner can diagnose its own misspecification. A rational
  forecast can learn the price of every question that settles almost
  surely, yet no finite-prefix testing scheme can reliably tell
  rational from irrational biases at every truth.
- [The internal structure of probability zero](docs/PROBABILITY_ZERO.md)
  shows that every sublocale of the random fair-coin space is the join
  of its null parts. No nonempty null part there carries a probability
  σ-valuation of its own.
- [What probability zero remembers](docs/RECONSTRUCTION_GUIDE.md)
  gives several reconstructions of the full sublocale lattice. Two of the
  [smaller null orders](docs/NO_EXACT_PARTS.md) share only the empty
  sublocale. Either suffices on its own.
- [A relation on Boolean sublocales](docs/BOOLEAN_RECONSTRUCTION.md)
  recovers the original observable logic. On the coin all the vertices
  are null. Keep only whether a pair has a common Boolean upper bound.
  Alternatively, [dense exact exceptions](docs/DENSE_RECONSTRUCTION.md)
  recover the entire region lattice with its smallest dense part.
- [Every interval](docs/RELATIVE_NULLS.md) of the coin lattice is
  determined by its zero increments. A [countability test](docs/INTERVALS.md)
  decides when it is a σ-frame's region lattice. [Laws on quotients](docs/QUOTIENT_LAWS.md)
  characterize the prices that descend.
- [Null intersections](docs/INTERNAL_RARITY.md) admit their own
  bounded-join reconstruction. [Products](docs/NULL_PRODUCTS.md)
  realize every infinite test size up to the continuum inside each
  nonempty exact null. [Matching both intervals](docs/BOUNDARY_TWINS.md)
  around a null base can still miss its ambient position.
- [One specified symmetry](docs/SHIFT_RECONSTRUCTION.md) of the order
  of exact exceptions recovers both the observable opens and the
  fair law. A second symmetry fixes all coordinates. In general
  [coframe maps are piecewise locale maps](docs/PIECEWISE_MAPS.md)
  under the stated regularity and countability assumptions.
- [Fair mixtures](docs/MIXTURE_BANDS.md) recover the classical measure
  algebra and its prices. A symmetry fixing the fair law can fail to
  [act on regions](docs/MARKED_FACES.md). Marking which probabilities
  agree about observable zeros recovers [the logic itself](docs/MIXTURE_RECONSTRUCTION.md).
- [A single discrete test](docs/DISCRETE_TEST.md) characterizes
  reconstruction from probabilities with marked certainty faces.
  [Two regular logics](docs/CROWDED_COUNTEREXAMPLE.md) have identical
  probabilities on all complemented regions and different lattices.
- [Which tests could be observable?](docs/ALL_LOGICS.md)
  characterizes the possible families inside the reconstructed lattice.
  For [copies of the original logic](docs/OBSERVABLE_RECOGNITION.md)
  the size of the requested family matters.
  Any finite list of complemented regions can be made clopen together.
  Some countable lists cannot even be made open.
- [The logic of random coins](docs/COIN_LOGIC.md) gives a proof of
  Simpson's regular classification and a nonregular example with the
  same measured lattice and a different σ-frame of observations.
  [Without a countable basis](docs/REGULAR_PRESENTATIONS.md), even
  regular presentations can have different abstract logics.
- [The exact selection criterion](docs/NULL_CRITERION.md) governs
  reconstruction beyond countable bases. [Two almost-open examples](docs/NULL_COUNTEREXAMPLE.md)
  have isomorphic null orders and different sublocale lattices, even
  though each region in each example is generated by its null parts.
  The [sharp basis bound for detecting regions](docs/DETECTION_THRESHOLD.md)
  is the cofinality of the null ideal. [Measured copies of the
  coin](docs/COIN_COPIES.md) give a reconstruction at arbitrary weight
  for regular pointless logics carrying a faithful probability.
  [Actions of one monoid](docs/COPY_ACTIONS.md) classify all such
  measured logics and their maps.
- [Which exact exceptions survive?](docs/SURVIVAL.md) gives four
  intrinsic conditions. One answer pattern fixes all comparisons
  between inverse images of nulls. [Continuum many queries](docs/DISAPPEARANCE_TESTS.md)
  are necessary to tell all null pieces apart.
- [Can we isolate an exception?](docs/EXACT_EXCEPTIONS.md) gives the
  same criterion for a game, an observation and a sequence of rare
  errors. One nonempty null region has no nonempty part that any of
  these can isolate.
- [Conditioning at zero](docs/CONDITIONING_AT_ZERO.md) constructs opposite
  limiting bets from the same filter of reports and tests finite
  coherence against countable purchases.
- [Two fair streams](docs/JOINT_RANDOMNESS.md) compares copying with
  independence. The diagonal is a null copy of the whole random coin
  locale. After taking the joint random quotient the first disagreement
  has mean waiting time two and its parity becomes decidable.
- [Limiting prices](docs/LIMITING_PRICES.md) explains why one null
  region can imitate every ambient probability law on clopens, another
  permits only copying, and a third experiment admits no limiting law.
  In each experiment a cheap open bet must oscillate.
- [Every countable list, or every bet?](docs/COUNTABLE_TESTS.md)
  gives an example where every ticket in a countable partition of
  certainty has limiting price zero. Convergence on all clopens would
  force a probability law.
- [Change of law](docs/CHANGE_OF_LAW.md) characterizes signed L¹ densities
  by preservation of null sublocales for finite laws on a fitted base.

See [the research directions](docs/RESEARCH_DIRECTIONS.md) for the remaining
questions and [the Lean entry points](docs/INTEGRATION_API.md#almost-sure-laws-and-null-sublocales)
for the precise hypotheses.

## What survives without points?

[Read the illustrated introduction](output/pdf/LocaleLean.pdf). Start with a
coin, a bell and a question about how long to wait. Pages 2–17 follow the Lean
examples below. The last two pages give background on impossible lists and
Banach–Tarski, outside the scope of the formalization.

- [Probability without points](LocaleLean/Integration/RandomCantorPoint.lean).
  The random Cantor quotient has a faithful probability valuation and no
  σ-frame points, even abstract homomorphisms to `Prop`.
- [When is the first heads?](LocaleLean/Integration/FirstHeads.lean).
  On this quotient the event “the first heads occurs on an odd-numbered toss”
  is clopen. Its indicator has expectation 2/3. No clopen of the original
  Cantor space represents this event on the quotient.
- [An increasing sequence of bets](LocaleLean/Integration/LayerCantor.lean).
  On the original space an open indicator suffices. The finite bets have
  expectations 1/2, 5/8, 21/32, … and converge in expectation to 2/3.
  A second bet paying for an opening tail raises the expectation to 7/6.
  Both bets pay with probability 1/6. Given an opening tail, the original
  bet wins with probability 1/3, even on the pointless quotient.
- [Two independent coin streams](LocaleLean/Integration/TonelliCantor.lean).
  Pay once if the first stream gets its first head on an odd toss or the
  second starts with tails. Both orders of integration give 5/6 on a
  product that itself has no points.
- [The exceptional coin stream](LocaleLean/Integration/FubiniCantor.lean).
  Every play pays a finite amount. Fixing one stream at all tails gives
  infinite average winnings and infinite average losses. The random
  quotient removes that exceptional section. Both integration orders give 1/3.
  The [average over Ben](LocaleLean/Integration/FirstHeadRepresentative.lean)
  is the continuous indicator that Ada’s first head lands on an even toss.
- [A game with no local bound](LocaleLean/Integration/UnboundedSections.lean).
  The payoff is continuous with expectation one. After averaging over
  Ben, every nonempty open on Ada’s random quotient still allows
  arbitrarily large averages.
- [A prize that needs losses](docs/SIGNED_GAMES.md). Pay one coin if an
  alarm never rings. A continuous game can match the prize on average
  with arbitrarily small expected losses. No such game avoids losses
  entirely. [The ticket construction](LocaleLean/Integration/RandomTicket.lean)
  also realizes every random Cantor open indicator as an average.
- [Play just one row](docs/POINTFREE_L1.md). Every signed L¹ class on
  random Cantor space is the average of a continuous two-stream game.
  Its norm is the infimum of the expected absolute payouts.
- [Would you sell for 99 cents?](docs/MARTINGALES.md) The fair price of
  the no-alarm prize converges in L¹. A single open of arbitrarily small
  probability accounts for the exceptions to uniform stabilization.
  Yet even a price above 99 cents can still fall to zero.
- [Can a new open tell us anything new?](docs/CONTINUOUS_CONDITIONING.md)
  The no-alarm prize becomes continuous after adding one open. Asking
  for every conditional probability gives a space determined entirely by
  the measured reports, even when the hidden experiment changes.
- [How many rounds of observation are there?](docs/CONDITIONING_ITERATION.md)
  Full conditioning stabilizes in one round. Request individual alarms
  instead and every subset of ℕ gives a distinct collection of tests,
  ordered exactly by inclusion.
- [Double or nothing](LocaleLean/Integration/DoubleOrNothing.lean).
  Bet everything on tails at each round. Expected wealth stays at one
  coin while the almost sure limit is zero. Every fixed clipping tends
  to zero in L¹, yet the original tables are never Cauchy in L¹.
- [The unit interval](LocaleLean/Integration/UnitInterval.lean). For the payoff
  `f(x) = x`, clopen simple minorants give zero. Horizontal integration gives
  1/2 and [agrees with mathlib](LocaleLean/Integration/LayerSpatial.lean)
  for every nonnegative lower semicontinuous function and Borel measure.

Edit the text and vector illustrations in [docs/showcase.py](docs/showcase.py).
Regenerate the PDF with `uv run --with reportlab==4.4.10 python docs/showcase.py`
or use Python with ReportLab installed. The script uses fontconfig, DejaVu
and optionally Literata 36pt. It runs separately from the Lean build.

## Build

The project pins Lean and mathlib to **v4.36.0**. With `elan` installed:

```sh
lake exe cache get
lake build
```

`lean-toolchain`, `lakefile.toml`, and `lake-manifest.json` record the compiler
and dependency versions. Update them together when migrating. `lake build`
checks every module under `LocaleLean/`, including files outside the root imports.

## Pointfree integration in Lean

The [notation](LocaleLean/Integration/Notation.lean) is opt-in. The function
already describes a payoff on the entire locale, so the integral needs no
point variable. Here `g •ₗ μ` gives each open the integral of g over it.

```lean
import LocaleLean.Integration.LayerDensity
open LocaleLean.Integration
open scoped LocaleIntegral

variable {X : Type*} [SigmaFrame X] (μ : SigmaValuation X) (f g : 𝓛₊ X)

example : (∫ₗ f ∂(g •ₗ μ)) = ∫ₗ g * f ∂μ :=
  layerIntegral_density μ g f

example (U : X) : (∫ₗ 𝟙ₒ U * f ∂μ) = ∫ₗ[U] f ∂μ :=
  layerIntegral_indicator_mul μ U f
```

[Change of density](LocaleLean/Integration/LayerDensity.lean) allows infinite
mass and infinite payoffs. It [agrees with mathlib’s `withDensity`](LocaleLean/Integration/LayerDensityComparison.lean)
for Borel measures.

## Where to resume

- [Lower reals and threshold opens](docs/LOWER_REALS.md) explains the presentation, increasing limits and horizontal integral.
- [Integration API guide](docs/INTEGRATION_API.md): choosing an integral and packaging nonnegative inputs.
- [FEATURE_TRACKER.md](FEATURE_TRACKER.md): living feature queue, dependencies, and architectural choices.
- [ROADMAP.md](ROADMAP.md): the broader mathematical development and open problems.
- [ROADMAP_INTEGRATION.md](ROADMAP_INTEGRATION.md): integration status and next steps.
- `LocaleLean/Integration/`: clopen elements, characteristic functions, and rational
  simple functions with disjoint partition normalization and coefficient comparison
  on common refinements. The nonnegative simple integral is representation-independent,
  additive, homogeneous for nonnegative rational scalars, and monotone in the
  analytic order. Analytic nonnegativity is equivalent to having a nonnegative
  representation. Simple functions form a sublattice of the analytic function
  lattice; positive parts, negative parts, and absolute values are nonnegative
  simple functions. Integration over opens uses restricted valuations; over clopens,
  it agrees with multiplication by the indicator and adds over disjoint regions.
  The indefinite simple integral is itself a σ-valuation, giving continuity from
  below and countable additivity over disjoint opens.
  Integrating against a simple density equals integrating the product; successive
  weightings multiply their densities.
  Signed simple integration uses a finite absolute-value integral, agrees with the
  nonnegative integral, is additive and homogeneous for all rational scalars, and
  respects the analytic order on integrable simple functions.
  Absolute-value and difference estimates control signed integrals; domination of
  absolute values preserves simple integrability.
  Signed restriction accepts integrability on the region, preserves the finite
  integral laws, and agrees with clopen indicator multiplication.
  [Cantor cylinder expectations](LocaleLean/Integration/Cantor.lean) connect this
  integral to fair coin flips: a rational payoff on the first `n` flips has
  expectation equal to the average over all bit patterns, the expected number of
  heads is `n / 2`, and a centered flip has expectation zero.
  Continuous functions and pointfree functions on opens now convert in both
  directions; evaluation preserves arithmetic and detects analytic order. Cantor
  payoffs evaluate to their table entries, with matching uniform error bounds.
  Every continuous Cantor function, including its pointfree representation, now
  admits uniform approximation by rational prefix payoffs. Their averages define
  continuous Cantor expectation, independently of the approximations chosen. This
  extends the simple integral, is real linear and monotone, and preserves uniform
  limits; table approximation errors bound the errors in their averages.
  On an arbitrary σ-frame, `lowerIntegral` takes the supremum of nonnegative
  simple integrals below the integrand. It is analytically monotone and agrees
  with the nonnegative simple integral, including infinite values. General
  approximation and convergence require additional hypotheses.
  For continuous Cantor functions and any finite Borel measure, comparison with
  mathlib now identifies the lower integral and supports monotone convergence,
  nonnegative additivity, an indefinite valuation, Fatou, signed integration and
  dominated convergence. See the [scope decision](docs/decisions/SPATIAL_CONVERGENCE.md):
  limits there must belong to the continuous function class.
- [Horizontal integration](LocaleLean/Integration/Layer.lean) works on arbitrary
  σ-frames for nonnegative extended [lower-real functions](LocaleLean/LowerReals.lean).
  It integrates indicators of arbitrary opens, commutes with increasing limits
  and measure-preserving pullback, and gives a σ-valuation on regions.
  [Additivity](LocaleLean/Integration/LayerAdd.lean) follows from increasing
  [approximation by open steps](LocaleLean/LowerReals/Approximation.lean).
  This also gives a countable sum formula with no finiteness assumptions.
  [Comparison](LocaleLean/Integration/LayerComparison.lean) with the clopen
  construction gives an inequality in general and equality for nonnegative
  uniform simple limits under probability valuations.
- [Product valuations](LocaleLean/Integration/Product.lean) on the σ-frame
  tensor are uniquely determined by rectangle masses. [Pointfree Tonelli](LocaleLean/Integration/Tonelli.lean)
  identifies both iterated integrals with the product integral for every
  nonnegative extended lower function. Neither valuation needs to be σ-finite.
  See the [proof idea](docs/LOWER_REALS.md#two-independent-coin-streams)
  and [Lean examples](docs/INTEGRATION_API.md#products-and-tonelli).
- [Signed Fubini](LocaleLean/Integration/Fubini.lean) works for differences
  of integrable lower functions and for [pointfree real functions with
  finite absolute integral](LocaleLean/Integration/FubiniContinuous.lean).
  The exceptional sublocale has outer measure zero. On finite fitted bases
  the [random quotient](LocaleLean/Integration/SignedLayer.lean) turns
  agreement of signed integrals on opens into equality of cross sums.
  See the [signed API](docs/INTEGRATION_API.md#signed-fubini).
- [Continuous representatives](LocaleLean/Integration/Representative.lean)
  exist exactly when some presentation of the class on the random quotient
  has separated cuts for both parts. See [how to obtain an open cover](docs/LOWER_REALS.md#what-supplies-an-open-cover)
  and [the Lean tests](docs/INTEGRATION_API.md#continuous-representatives).
- [Pointfree L¹](LocaleLean/Integration/L1Representation.lean) is a real Banach
  space of signed classes. When every open is a countable join of clopens,
  it is the completion of integrable rational tables in integral distance.
  [Converse Fubini](LocaleLean/Integration/ConverseFubini.lean) realizes
  every class using a geometric draw. For finite valuations on fitted bases,
  [passage to Ran](LocaleLean/Integration/L1Random.lean) is a linear isometry
  onto the whole signed space. See the [Lean API](docs/INTEGRATION_API.md#pointfree-l1-and-converse-fubini).
- [Conditional expectation](LocaleLean/Integration/ConditionalExpectation.lean)
  gives contractive projections for finite observations and their increasing
  limits. [Uniformly integrable martingales](LocaleLean/Integration/Martingale.lean)
  converge in L¹. The [maximal inequality](LocaleLean/Integration/Maximal.lean)
  controls the entire tail. With only an L¹ bound the
  [almost sure limit](LocaleLean/Integration/AlmostSure.lean) is integrable
  and the [divergence sublocale](LocaleLean/Integration/MartingaleDivergence.lean)
  has outer measure zero. On generating filtrations the cell ratios
  [characterize signed densities](LocaleLean/Integration/ValuationDerivative.lean).
  See the [Lean API](docs/INTEGRATION_API.md#conditional-expectation-and-martingales).
- [Continuous conditioning](LocaleLean/Integration/ConditionalLaw.lean)
  gives simultaneous event probabilities on a canonical refinement of
  a finite faithful fitted report space with generating finite reports.
  [Calibration](LocaleLean/Integration/ConditioningCalibration.lean)
  on the old opens determines each continuous probability. See the
  [Lean API](docs/INTEGRATION_API.md#continuous-conditioning) and
  [research directions](docs/RESEARCH_DIRECTIONS.md).
- [What does the measure algebra forget?](docs/MEASURE_ALGEBRA.md)
  For a finite Borel measure on fitted opens, full conditioning gives
  exactly the classical measure algebra. An interior operator recovers
  the random quotient. On fair coins the possible operators contain the
  inclusion order of all subsets of ℕ. See the
  [Lean API](docs/INTEGRATION_API.md#measure-algebra).
- [Which events can we certify?](docs/INTERIOR_REPRESENTATION.md)
  Two tests characterize the interiors on a probability algebra that
  arise from fitted random locales. The mass of the certifiable part
  of each event determines the entire operator. Both tests are necessary
  even on the fair-coin algebra.
- [Certified bets](docs/CERTIFIED_BETS.md) characterize the same random
  locales using only ticket prices. The ordinary probability of a bet
  is the largest limiting certified price along decreasing approximations.
  See the [Lean API](docs/INTEGRATION_API.md#certified-bets).
- [Dutch-book games](docs/DUTCH_BOOKS.md) distinguish defense against a
  sure loss from the ability to hedge. Changing the order of moves in
  the resale game tests whether the opposite answer is observable.
  See the [Lean API](docs/INTEGRATION_API.md#betting-strategies).
- [Simple integral transport](LocaleLean/Integration/Pullback.lean): measure-preserving
  σ-frame maps preserve nonnegative and signed simple integrals and absolute
  integrability. The [random quotient specialization](LocaleLean/Integration/RandomQuotient.lean)
  requires a finite source valuation and a fitted source σ-frame.
- [Uniform-limit integration](LocaleLean/Integration/Uniform.lean): under probability
  valuations, analytic uniform simple approximations have a unique intrinsic integral
  limit, preserved by measure-preserving maps. [Continuous random Cantor expectations](LocaleLean/Integration/RandomCantorContinuous.lean)
  agree with their source expectations, with real linearity and finite-table error bounds.
  [UniformLower.lean](LocaleLean/Integration/UniformLower.lean) identifies the
  lower integral on the common nonnegative domain, including after transport.
- [Random Cantor expectations](LocaleLean/Integration/RandomCantor.lean): fittedness
  is proved from regularity and second countability. The random quotient carries
  a faithful probability valuation and preserves finite coin-flip payoff averages,
  expected heads counts and centered-flip expectations.
- [Random quotient valuation](LocaleLean/Measure/RandomQuotient.lean): for a finite
  valuation on a fitted σ-frame, the quotient carries a unique compatible
  valuation preserving total mass. It is faithful and remains a probability
  valuation when the original one is.

The three earlier proof gaps are resolved. [Pullback preserves binary joins](LocaleLean/PullbackSublocale.lean)
on arbitrary σ-frames. [Cozero elements](LocaleLean/SigmaFrame/Cozero.lean)
form a completely regular σ-frame in any σ-frame. The proposed stronger
meet rule fails on the [three-element chain](LocaleLean/SigmaFrame/RegularCounterexample.lean).

After `lake build`, run `lake env lean scripts/CheckAxioms.lean` to
check the axiom dependencies of every project declaration. The audit
also checks coverage of the source modules. See the [proof-gap
record](FEATURE_TRACKER.md#independent-proof-gap-lane) for the corrected
hypotheses on restriction of the completely below relation.
