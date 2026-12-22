# Feature tracker and dependency order

Updated 2026-12-21.

This is the living work queue for LocaleLean, currently focused on the transition
from simple integration to approximation and general integration. Reorder, split,
and extend it as the mathematics becomes clearer. A recommended order is a guide,
not a commitment to complete every branch.

Use this document for **current status, dependencies, and next choices**.
[ROADMAP_INTEGRATION.md](ROADMAP_INTEGRATION.md) retains the mathematical motivation,
paper references, and longer-term questions; [ROADMAP.md](ROADMAP.md) covers the
broader locale, congruence, measure, and randomness development. Older session
estimates in those roadmaps are historical, not current effort estimates.

## Reading and maintaining the tracker

- **Done**: implemented and checked within the scope stated in the row.
- **Ready**: the prerequisites exist; the feature itself still needs work.
- **Planned**: implementation prerequisites are unfinished.
- **Decision**: the target statement, hypotheses, or construction needs to be chosen.
- **Exploratory**: a possible branch without an agreed implementation plan.
- Size **S / M / L** means a small API extension / a substantial theorem or module /
  a multi-module development. **?** means research uncertainty dominates. These are
  relative estimates, not promises about elapsed time.

Dependencies describe the proposed proof route. For unfinished mathematics they are
provisional: discovering a better proof can remove an edge. “Helpful” and “parallel”
notes are not hard prerequisites. In particular, a decision can be investigated
before the implementation it will eventually govern.

Keep IDs stable when reordering. On completing a feature, record its theorem/file,
actual hypotheses, and any narrower scope than originally proposed. Add new rows
with a dependency and an observable completion criterion. Split large rows when
one part can ship independently. Update the short recommended sequence as priorities
change; avoid maintaining competing next-task lists in the other roadmaps.

## Completed foundations

| ID | Feature and actual scope | Evidence |
|---|---|---|
| BASE-01 | σ-frames, homomorphisms, sublocales, congruences, and substantial presentation machinery | [ROADMAP.md](ROADMAP.md), sections 1–6 and 9 |
| BASE-02 | Valuations, restriction, countable additivity, outer extension, and random sublocales | [SigmaValuation.lean](LocaleLean/Measure/SigmaValuation.lean), [Random.lean](LocaleLean/Random.lean) |
| BASE-03 | Pointfree real functions `C X`, real algebra, analytic lattice, and Riesz identities | [Algebra.lean](LocaleLean/Reals/Algebra.lean), [Lattice.lean](LocaleLean/Reals/Lattice.lean), [MinMaxOps.lean](LocaleLean/Reals/MinMaxOps.lean) |
| BASE-04 | Cantor probability valuation and the random-sequence locale | [CantorSpace.lean](LocaleLean/CantorSpace.lean), [CantorRandom.lean](LocaleLean/CantorRandom.lean) |
| INT-01 | Clopen indicators and rational simple functions; ring closure | [Characteristic.lean](LocaleLean/Integration/Characteristic.lean), [Simple.lean](LocaleLean/Integration/Simple.lean) |
| INT-02 | Disjoint normalization, common refinements, coefficient equality and analytic-order comparison | [Partition.lean](LocaleLean/Integration/Partition.lean), [CommonRefinement.lean](LocaleLean/Integration/CommonRefinement.lean), [Order.lean](LocaleLean/Integration/Order.lean) |
| INT-03 | Simple-function lattice closure, positive/negative parts, and absolute value | [Lattice.lean](LocaleLean/Integration/Lattice.lean) |
| INT-04 | Representation-independent nonnegative simple integral; additivity, rational homogeneity, and monotonicity | [Integral.lean](LocaleLean/Integration/Integral.lean), [Order.lean](LocaleLean/Integration/Order.lean) |
| INT-05 | Restricted nonnegative simple integrals on opens, with clopen indicator identities | [Restriction.lean](LocaleLean/Integration/Restriction.lean) |
| INT-06 | Indefinite simple integral is a valuation; continuity from below in the region and countable additivity | [Indefinite.lean](LocaleLean/Integration/Indefinite.lean) |
| INT-07 | Nonnegative simple-density formula and composition of weightings | [Density.lean](LocaleLean/Integration/Density.lean) |
| INT-08 | Absolutely integrable signed simples, partition formula, rational linearity, and analytic monotonicity | [Signed.lean](LocaleLean/Integration/Signed.lean) |

The [axiom audit](scripts/CheckAxioms.lean) checks the dependencies of
declarations in every project module. The previous foundational gaps
are addressed [below](#independent-proof-gap-lane).
General monotone convergence now holds for
`layerIntegral`. Signed convergence on arbitrary locales and transport of the
outer measure to the dual function target remain open.

## Recommended sequence

For probability, start with the [worked strong law](docs/COIN_FREQUENCIES.md).
**PROB-10–20** cover the strong law and the
[internal structure of zero](docs/PROBABILITY_ZERO.md). **PROB-33–37**
connect simultaneous randomness, local deadlines and
[learning under misspecification](docs/MISSPECIFIED_LEARNING.md). The most useful
next comparisons are the observations needed for one specified process,
which limiting prices survive a restricted observation protocol, and
how noisy comparisons change the results for matching streams.
The [research directions](docs/RESEARCH_DIRECTIONS.md) specify the examples
and the hypotheses to test.

**FIN-01, FIN-02, and APP-01 are done:** finite estimates, signed restriction,
and concrete Cantor expectations are available. **ARCH-01 is resolved for the
first concrete theorem:** uniform approximation of continuous Cantor functions by
rational prefix payoffs. See [the decision and exact statements](docs/decisions/CANTOR_APPROXIMATION.md).

**APP-02 is complete:** both ordinary and pointfree continuous Cantor functions
admit uniform rational prefix approximation. The finite-prefix oscillation proof
and the final analytic-order bound are in
[CantorApproximation.lean](LocaleLean/Integration/CantorApproximation.lean).

**APP-04 is complete:** continuous Cantor expectation is a real linear, monotone
functional, obtained as a choice-independent limit of simple expectations. Uniform
error controls expectation error, and uniform limits preserve expectation.

**GEN-01 and GEN-02 are complete:** the extended-nonnegative lower integral is
defined for any σ-frame and valuation, is analytically monotone, and agrees
with the nonnegative simple integral. No general approximation hypothesis is assumed.

**APP-05 and the spatial GEN-03–05 lane are complete.** For continuous Cantor
functions and finite Borel measures, the lower integral agrees with classical
integration. Monotone convergence, nonnegative additivity, an indefinite valuation,
Fatou, signed integration and dominated convergence are now proved. The
[scope decision](docs/decisions/SPATIAL_CONVERGENCE.md) records the exact hypotheses
and the use of mathlib's classical convergence theorems through the comparison.

**API-01/02 are complete:** `NonnegFunction` carries the nonnegativity proof,
`nonnegIntegral` exposes the intended domain, and the
[API guide](docs/INTEGRATION_API.md) selects public entry points and comparison rules.

**PROB-01A is complete:** a finite valuation on a fitted σ-frame descends uniquely
to its random quotient, preserving mass and becoming faithful. General quotient
descent needs only constancy on congruence classes; its proof does not require
finiteness or fittedness. See the [quotient decision](docs/decisions/RANDOM_QUOTIENT_VALUATION.md).

**PROB-01B is complete under explicit hypotheses:** measure-preserving σ-frame
maps preserve rational simplicity, nonnegative simple integrals, absolute
integrability and signed simple integrals. The random quotient specialization
uses the finite valuation and fitted source from PROB-01A. The concrete Cantor example is now complete as PROB-01D.

**PROB-01D is complete for Cantor space:** the new closed-to-general fittedness
criterion proves `RegularFitted.isFitted_opens` for regular second-countable
spaces. The random Cantor quotient has an unconditional faithful probability
valuation and preserves rational simple expectations, including cylinder
probabilities, finite payoff averages, heads counts and centered flips.

**PROB-01C is complete for uniform simple limits under probability valuations:**
`uniformIntegral` is defined intrinsically on functions admitting analytic uniform
simple approximations. Every such approximation has the same integral limit,
and measure-preserving maps preserve it. Every continuous Cantor function
transports into this domain on the random quotient, retaining its continuous
expectation.

**PROB-01E is complete.** The uniform and lower integrals agree on nonnegative
uniform simple limits for probability valuations. This gives the quotient
lower integral of a transported nonnegative continuous Cantor function.

**PROB-01F is complete.** The random Cantor quotient has no σ-frame points.
The parity of the first heads gives a quotient clopen with expectation 2/3
and no clopen lift. See the [illustrated examples](output/pdf/LocaleLean.pdf).

**ARCH-04, LREAL-01–03 and GEN-03G/04G are complete for nonnegative lower reals.**
The [threshold presentation](docs/LOWER_REALS.md) supports open indicators,
countable suprema and horizontal integration. The integral agrees with mathlib
for Borel measures. The interval example proves a strict improvement over the
clopen approximation family.

**Pointfree addition is complete.** Finite sums of rational open steps
approximate every lower function from below. This gives additivity of the
integral, a countable sum formula and uniqueness given the open-step values
and preservation of increasing limits.

**LREAL-05 is complete.** Lower functions form a commutative semiring.
Weighting twice multiplies the densities. The pointfree proof extends to
regions and measure-preserving pullbacks and agrees with mathlib’s
`withDensity` on Borel measures. See the [notation and examples](docs/INTEGRATION_API.md#notation-and-change-of-density).

1. For **GEN-05G**, decide how to express a lower limit. Arbitrary countable
   intersections of opens need not be open, so the usual tail infima require
   separate justification.
2. Use **L1-01A–C** for signed limits in integral distance. **ARCH-02**
   remains a separate question about the outer measure.
3. **EX-01** is an independent example.

## Strategic targets and tradeoffs

| Target | Why pursue it | First observable payoff | Main unresolved issue |
|---|---|---|---|
| Expectation on random locales | Connect the integration development with the project's original randomness theory | Restricting an integrable rational simple function to a random quotient preserves its integral | Identify further quotient functions beyond transported continuous functions and clopen indicators |
| Completion in integral distance | Admit limits without first representing every limit as a pointfree real function | A complete space obtained from simples modulo zero integral distance, with an extended integral | Scalar extension, interpretation of zero distance, and identification with a function space are separate proofs |
| Structural pointfree convergence | Prove results directly on a σ-frame | Monotone convergence via rational horizontal strips | Signed limits need a richer domain |
| Lower-real functions | Use positive evidence of strict lower bounds | Open indicators, the first-heads limit and the unit interval calculation | Signed limits and the treatment of upper bounds |

The Cantor example now includes a genuinely new clopen on the quotient.
The expectation comparison for transported functions uses uniform approximation
and avoids assuming that every quotient clopen lifts.

## API consolidation and examples

| ID | Feature | Status / size | Depends on | Completion criterion |
|---|---|---|---|---|
| API-01 | Make the lower integral's intended domain explicit | Done | GEN-01–02 | [Nonnegative.lean](LocaleLean/Integration/Nonnegative.lean): `NonnegFunction` with analytic order, explicit constructors, and `nonnegIntegral`; compatibility, monotonicity, simple agreement and bounds. [NonnegativeCantor.lean](LocaleLean/Integration/NonnegativeCantor.lean) supplies ordinary continuous inputs and bundled spatial comparison/additivity/restriction. The old empty-family convention is unchanged. |
| API-02 | Preferred public integration interface | Done | API-01, INT-08, APP-04–05, GEN-05B, COMP-01 | [API guide](docs/INTEGRATION_API.md) selects nonnegative, simple signed and spatial entry points, documents their hypotheses and output types, and locates comparison/restriction lemmas. Existing definitions remain compatible. |
| EX-01 | Dominated convergence beyond uniform convergence | Ready / S–M | GEN-05C, APP-01 | Exhibit continuous Cantor payoffs converging pointwise to a continuous limit but not uniformly, with a common integrable bound; prove convergence of their expectations and the failure of uniform convergence. |

## Near-term finite work

| ID | Feature | Status / size | Depends on | Completion criterion |
|---|---|---|---|---|
| FIN-01 | Absolute-value estimate and domination | Done | INT-03, INT-08 | [Estimates.lean](LocaleLean/Integration/Estimates.lean): `SimpleIntegrable.abs`, `SimpleIntegrable.of_abs_le`, `abs_signedSimpleIntegral_le`, and `abs_signedSimpleIntegral_sub_le`. Domination uses analytic order and requires the dominated function to be simple. |
| FIN-02 | Signed restriction | Done | INT-05, INT-08; FIN-01 for the bound | [SignedRestriction.lean](LocaleLean/Integration/SignedRestriction.lean): `SimpleIntegrable.restrict`, `signedSimpleIntegralOn`, and `signedSimpleIntegralOn_eq_char_mul`. The integral and indicator formula require integrability only on the region. Includes the partition formula, linearity, monotonicity, absolute-value bound, and complementary-region identity. |
| FIN-03 | Signed density formula | Ready / M | INT-07, INT-08 | Relate integrability under a nonnegative simple density to the weighted product and prove the signed density identity, with explicit finiteness hypotheses. |

## Architecture decisions

| ID | Question | Status / size | Inputs | A useful resolution |
|---|---|---|---|---|
| ARCH-01 | Which functions can our simple functions approximate? | Done (concrete target) | INT-01–04; APP-01 | [Decision](docs/decisions/CANTOR_APPROXIMATION.md): continuous real-valued functions on Cantor space, uniformly approximated by rational prefix payoffs; pointfree error expressed with `AnLE'`. See APP-03 for general approximation by open steps in the lower-real domain. |
| ARCH-02 | How does the existing sublocale measure pair with the function target? | Decision / ? | BASE-01–03, INT-05–06 | Specify the measure domain, function codomain, complement convention, and required construction. A theorem or a demonstrated obstruction is a useful result. |
| ARCH-03 | What is the first function-limit construction? | Done for increasing lower-real sequences and continuous Cantor limits | BASE-03, ARCH-04 for lower reals | `LowerFunction.supSeq` takes countable joins of strict threshold opens. The [spatial decision](docs/decisions/SPATIAL_CONVERGENCE.md) covers supplied continuous limits. Signed general limits remain open. |
| ARCH-04 | Which lower reals, and in which role? | Done | BASE-03, GEN-01 | [Decision and comparisons](docs/LOWER_REALS.md). Nonnegative extended lower-real integrands with rounded rational thresholds and countable suprema. Valuations and integrals retain classical `ℝ≥0∞` outputs. |

Two constraints should remain visible when these choices change:

- **Enough cells is substantive.** Our simples use complemented elements of `X`.
  In the frame of opens of a connected space, the only such cells are empty and
  whole, so these simples are rational constants. An unrestricted approximation
  claim for arbitrary `X` would therefore be wrong. Possible responses include
  additional hypotheses, a richer function target, or a different approximation family.
- **Order duality is not valuation transport.** The outer extension is a valuation
  on `SigmaSublocale L`; the proposed general-function target is its order dual.
  Monotonicity and joins/meets change under duality. ARCH-02 must resolve this;
  existing clopen dual equivalences do not settle it.

## Approximation and general integration

| ID | Feature | Status / size | Depends on | Completion criterion |
|---|---|---|---|---|
| APP-01 | Cantor cylinder expectations | Done | BASE-04, INT-01–04, INT-08 | [Cantor.lean](LocaleLean/Integration/Cantor.lean): `cylinder_probability`, disjoint and exhaustive prefix cylinders, `prefixPayoff_mul_char`, and `expectation_prefixPayoff` (uniform average of any rational payoff table). Includes head-count expectation `n / 2` and centered-flip expectation zero. [ClopenTopology.lean](LocaleLean/Integration/ClopenTopology.lean) bundles topological clopens. No general approximation claim. |
| APP-02 | Concrete bounded approximation | Done | APP-02A–C | Both target statements in the [decision](docs/decisions/CANTOR_APPROXIMATION.md) are proved in [CantorApproximation.lean](LocaleLean/Integration/CantorApproximation.lean). Continuous Cantor functions, rational prefix payoffs, uniform error; no monotonicity or computability assertion. |
| APP-02A | Ordinary/pointfree function bridge | Done | BASE-03, APP-01 | [Reals/Evaluation.lean](LocaleLean/Reals/Evaluation.lean): `ofContinuous`, `evaluate`, both round trips, continuity, equality and analytic-order detection, and arithmetic. [Integration/Evaluation.lean](LocaleLean/Integration/Evaluation.lean): `evaluate_char`, `evaluate_prefixPayoff`, `prefixPayoff_error_iff`. Works on arbitrary topological spaces for the general bridge. |
| APP-02B | Uniform rational prefix approximation | Done | ARCH-01, Cantor product topology | `exists_prefix_oscillation` and `exists_rational_prefix_approximation` in [CantorApproximation.lean](LocaleLean/Integration/CantorApproximation.lean), via a finite cylinder subcover and rational coefficient choices. Includes empty-prefix support. |
| APP-02C | Pointfree uniform error bound | Done | APP-02A, APP-02B | `exists_prefixPayoff_approximation` and `exists_prefixPayoff_approximation_of_pointfree`: every `F : C (Opens (ℕ → Bool))` has a rational prefix payoff with analytic absolute error at most any positive rational `r`. Axiom-audited without `sorryAx`. |
| APP-03 | Approximation on a general target class | Done for lower reals | LREAL-02 | `LowerFunction.exists_staircase` supplies increasing sums of rational steps on nested opens. Approximation by two-sided clopen simples remains a separate question. |
| APP-04 | Continuous Cantor expectation by approximation | Done | APP-02, APP-01, INT-08 | [CantorExpectation.lean](LocaleLean/Integration/CantorExpectation.lean): `continuousExpectation`, `tendsto_expectation_of_uniform`, `continuousExpectation_eq_simple`, `continuousExpectationLinear` (real linearity), monotonicity, real constants, uniform error bounds, and uniform-limit continuity. Includes table-average convergence and quantitative approximation error. The finite error estimate uses signed monotonicity and rational constants directly. No general monotone/dominated convergence or mathlib integral comparison is claimed. |
| APP-05 | Lower integral and continuous Cantor expectation agree | Done | GEN-01–02, APP-02, APP-04, concrete COMP-01 | [CantorComparison.lean](LocaleLean/Integration/CantorComparison.lean): uniform nonnegative simple minorants, `lowerIntegral_eq_ofReal_integral`, `lowerIntegral_eq_lintegral`, `continuousExpectation_eq_integral`, and `lowerIntegral_eq_continuousExpectation`. Lower/classical comparison covers all finite Borel measures on Cantor space; expectation comparison specializes to fair coins. |
| GEN-01 | Lower integral defined by a supremum | Done | INT-02–04 | [Lower.lean](LocaleLean/Integration/Lower.lean): `lowerIntegral`, lower/upper bound rules, `lowerIntegral_mono`, and `lowerIntegral_pos_iff`. Works for any σ-frame and valuation, with values in `ℝ≥0∞`. Intended for analytic nonnegative integrands; outside that domain the admissible family is empty and the value is zero. No general approximation or additivity claim. |
| GEN-02 | Agreement on simple functions | Done | GEN-01, INT-04 | [Lower.lean](LocaleLean/Integration/Lower.lean): `lowerIntegral_eq_simpleIntegral`, including zero, indicator and nonnegative rational constant formulas, and simple-majorant bounds. No finiteness assumption; infinite simple integrals remain valid. |
| GEN-03 | Monotone convergence for integrands | Done (spatial scope) | GEN-01–02, concrete ARCH-03/COMP-01 | [CantorConvergence.lean](LocaleLean/Integration/CantorConvergence.lean): `lowerIntegral_tendsto_of_monotone`, `lowerIntegral_eq_iSup_of_monotone`. Continuous nonnegative Cantor functions, finite Borel measure, a.e. monotonicity and convergence to a supplied continuous nonnegative limit. |
| GEN-04 | Nonnegative additivity and indefinite valuation | Done (spatial scope) | Concrete COMP-01, GEN-01–02 | [CantorConvergence.lean](LocaleLean/Integration/CantorConvergence.lean): `lowerIntegral_add`, `integralValuation`, `integralValuation_eq_restricted_lower`, `lowerIntegralOn_iSup`. Same continuous Cantor/finite-measure scope; valuation restriction agrees with measure restriction. |
| GEN-05 | Fatou, signed integration, dominated convergence | Done (spatial scope) | GEN-05A–C | Split below. These are transported classical results for the chosen continuous Cantor function class, not arbitrary-locale or arbitrary-measurable-function theorems. |
| GEN-05A | Fatou inequality | Done (spatial scope) | Concrete COMP-01, GEN-01–02 | `lowerIntegral_fatou`: a nonnegative continuous minorant of the a.e. extended-nonnegative liminf gives the integral liminf bound. The liminf itself need not be continuous. |
| GEN-05B | Signed spatial integration | Done (spatial scope) | Concrete COMP-01, GEN-01–02 | `spatialIntegral`, `spatialIntegralLinear`, `spatialIntegral_mono`, `spatialIntegral_eq_signedSimpleIntegral`, `spatialIntegral_eq_lower_parts`. Every continuous Cantor function is integrable for a finite Borel measure. |
| GEN-05C | Dominated convergence | Done (spatial scope) | Concrete COMP-01, GEN-05B | `spatialIntegral_dominated_convergence` and `continuousExpectation_dominated_convergence`: continuous integrands and supplied continuous limit, a.e. convergence, any real integrable bound; uniform convergence is unnecessary. |
| GEN-03G | General-locale integrand convergence | Done for lower reals | LREAL-02, BASE-02 | [Layer.lean](LocaleLean/Integration/Layer.lean) proves `layerIntegral_supSeq` for any σ-valuation and monotone sequence. [LayerCantor.lean](LocaleLean/Integration/LayerCantor.lean) applies it to the first-heads bet. |
| GEN-04G | General-locale additivity and indefinite valuation | Done for lower reals | LREAL-03 | [LayerAdd.lean](LocaleLean/Integration/LayerAdd.lean) proves `layerIntegral_add` and `layerValuation_add` for arbitrary σ-valuations. [LayerCantor.lean](LocaleLean/Integration/LayerCantor.lean) computes the expectation of two overlapping bets. |
| GEN-05G | General-locale Fatou and signed convergence | Planned / L–? | GEN-03G, GEN-04G, general limit architecture | Extend Fatou, signed integration and dominated convergence to the chosen general function class. The spatial results do not settle these hypotheses. |

Important distinctions:

- **An infinite integral value already exists in the current API.** Extended-real
  *functions* are a separate issue. GEN-01 can return infinity without building them.
- INT-06 proves continuity when the **region varies and the simple integrand stays
  fixed**. GEN-03 varies the integrand and is proved only in the stated spatial
  class; it is not supplied by INT-06 or GEN-01–02.
- The pointwise join of frame-hom values is not in general an analytic supremum of
  real functions. Function limits must respect the ray presentation and analytic order.
- A lower integral can be well-defined and agree on simples while still having too
  few approximants to capture the intended general functions. GEN-02 does not settle ARCH-01.

## Nonnegative extended lower reals

The generators record evidence for `q < f`. They correspond to `upperRay q`
in the two-sided real presentation. See [the lower-real notes](docs/LOWER_REALS.md)
for the laws and the proof of monotone convergence.

| ID | Feature | Status / size | Depends on | Completion criterion |
|---|---|---|---|---|
| LREAL-01 | Lower-real values and presentation | Done | ARCH-04 | [LowerReals.lean](LocaleLean/LowerReals.lean) proves the universal property. [Indicator.lean](LocaleLean/LowerReals/Indicator.lean) includes rational steps, zero, infinity and arbitrary open indicators. |
| LREAL-02 | Pointfree lower-real functions and limits | Done | LREAL-01 | `NonnegFunction.lowerEmbedding`, `LowerFunction.isLUB_supSeq` and the [spatial equivalence](LocaleLean/LowerReals/Spatial.lean) with lower semicontinuous functions. |
| LREAL-03 | Integration for lower-real functions | Done | LREAL-02, BASE-02 | [Layer.lean](LocaleLean/Integration/Layer.lean) covers steps, monotonicity, increasing limits, pullback and region valuations. [Clopen comparison](LocaleLean/Integration/LayerComparison.lean), [strict gap](LocaleLean/Integration/UnitInterval.lean) and [Borel comparison](LocaleLean/Integration/LayerSpatial.lean) are proved. [Addition](LocaleLean/LowerReals/Add.lean) and [open-step approximation](LocaleLean/LowerReals/Approximation.lean) give additivity, the countable sum formula and uniqueness in [LayerAdd.lean](LocaleLean/Integration/LayerAdd.lean). |
| LREAL-04 | Lower-real-valued valuations or integral outputs | Exploratory / L–? | ARCH-04, LREAL-01; CONSTR-01 helpful | Decide whether one-sided value information is needed in the output as well as the integrand. If selected, specify valuation axioms and operations and prove a comparison with the existing `ℝ≥0∞`-valued theory. No output migration is currently required. |
| LREAL-05 | Multiplication and change of density | Done | LREAL-02/03, GEN-04G | [Mul.lean](LocaleLean/LowerReals/Mul.lean) proves the semiring laws and preservation of countable joins. [LayerDensity.lean](LocaleLean/Integration/LayerDensity.lean) proves the density identity on all σ-frames. [Comparison](LocaleLean/Integration/LayerDensityComparison.lean) recovers clopen simple densities and Borel measures. The [opening tails example](LocaleLean/Integration/LayerCantor.lean) gives probability 1/3 on the source and on the random quotient. |

The two integrals have distinct domains. `lowerIntegral` uses clopen simple
minorants of a two-sided real function. `layerIntegral` uses one-sided threshold
opens and admits infinite function values. For nonnegative real inputs the
former is bounded by the latter, with equality on uniform simple limits for
probability valuations. On the unit interval the coordinate gives 0 and 1/2.
The implemented joins are countable. Arbitrary directed completeness,
subtraction, signed convergence and constructive outputs require separate work.
The audited results use classical choice.

## Larger branches and their payoffs

| ID | Branch | Status / size | Starting dependencies | First milestone / tradeoff |
|---|---|---|---|---|
| BRIDGE-01 | Integrate with the existing outer measure on sublocales | Planned / L–? | ARCH-02, BASE-02, INT-01–07 | Connect the finite integral to the chosen sublocale interpretation. Prioritizes the project's original measure/randomness direction. |
| EXT-01 | Pointfree extended reals | Exploratory / L | BASE-03, ARCH-03; ARCH-04 to compare alternatives | Build a two-sided extended-real presentation and a precise comparison with finite reals; then construct selected limits. Compare its extra arithmetic and endpoint obligations with the narrower lower-real route. Not a prerequisite for every bounded theorem. |
| COMP-01 | Classical comparison | Done (finite-measure Cantor model); broader scope exploratory | INT-04–08, APP-02, APP-04 | [CantorComparison.lean](LocaleLean/Integration/CantorComparison.lean) compares signed/nonnegative simples and nonnegative continuous lower integrals for any finite Borel measure on Cantor space; fair-coin continuous expectation also agrees. Other spaces, infinite measures and broader measurable function targets remain separate. |
| PROB-01 | Expectations on random locales | Done for transported continuous Cantor functions; broader scope planned | PROB-01A–E | Parent target: connect `Ran(μ)` with integration, first preserving rational simple integrals under the quotient and then extending the result under explicit hypotheses. The broad outer-measure bridge is helpful but not assumed to be the only route. |
| L1-01 | Complete integrable simples in integral distance | Done on clopen-generated σ-frames | L1-01A–C | [Pointfree L¹](docs/POINTFREE_L1.md) realizes the separated completion inside the Banach space of signed classes. |
| PROB-02 | Conditional expectation and martingales | Done for increasing finite observations on finite valuations | L1-01 | [Martingales](docs/MARTINGALES.md) covers both tower laws, L¹ convergence under uniform integrability, a maximal inequality, almost sure convergence under an L¹ bound, a null divergence sublocale, signed densities, no-alarm prices and double or nothing. |
| PROB-03 | Canonical continuous conditioning | Done for open events over finite faithful fitted bases with generating reports | PROB-02, PRODUCT-03 | [Continuous conditioning](docs/CONTINUOUS_CONDITIONING.md) proves calibration, uniqueness, countable continuity on lower cuts and a characterization by deciding old reports. |
| PROB-04 | Logical structure of random locales | Partly proved, further questions | PROB-03, PRODUCT-01 | [Directions](docs/RESEARCH_DIRECTIONS.md) distinguish the results below from open questions about observation, dependence and extensions of pointfree proofs. |
| PROB-05 | Iteration of continuous conditioning | Done for finite fitted bases | PROB-03 | [One full round suffices](docs/CONDITIONING_ITERATION.md). The full refinement is faithful and Boolean. Partial requests on random Cantor space realize the powerset order of ℕ. |
| PROB-06 | Classical measure algebra and observable logic | Done for finite Borel measures on fitted opens | PROB-05 | [Comparison](docs/MEASURE_ALGEBRA.md) identifies the full refinement, recovers Ran by an interior operator, characterizes maps and exhibits a measured symmetry that moves an observable class outside the marking. |
| PROB-07 | Representation of observation interiors | Done for faithful finite measured Boolean σ-frames | PROB-06 | [Two independent tests](docs/INTERIOR_REPRESENTATION.md) characterize the interiors of fitted presentations. Boundaries or certified masses recover the operator. |
| PROB-08 | Numerical representation | Done for Boolean σ-frames of bets with ordinary probability | PROB-07 | [Certified bets](docs/CERTIFIED_BETS.md) characterize the price pairs before identifying null differences. Certified prices alone recover the unique dominating probability. |
| PROB-09 | Dutch books and hedge strategies | Done for ordinary probability and certified prices on Boolean σ-frames | PROB-08 | [Three games](docs/DUTCH_BOOKS.md) characterize fitted presentations. A hedge committed before the customer reveals their position works exactly when the opposite of the full-price bet is observable. |
| PROB-10 | Almost sure laws and local convergence | Done for decreasing open tails and countable families of L¹-bounded martingales over a finite fitted base | PROB-02, PROB-05 | [Deadlines](docs/ALMOST_SURE_LAWS.md) and [continuous limits](LocaleLean/Integration/LimitDescent.lean) use one bounded price and a common clopen cover. |
| PROB-11 | Nullity and internal laws | Done for faithful finite fitted bases, join theorem on random Cantor space | PROB-05 | [Null sublocales](docs/PROBABILITY_ZERO.md) are exactly the regions carrying no probability σ-valuation. [Null pieces](LocaleLean/Integration/NullPieces.lean) distinguish every sublocale in the coin example. |
| PROB-12 | Limits of preselected observations | Done on the random fair-coin locale | PROB-10, PROB-11 | [Displayed limit](LocaleLean/Integration/DisplayedLimit.lean) gives dense null divergence after any countable list and the exact limiting bit. |
| PROB-13 | Conditioning at zero and countable purchases | Done under the [stated hypotheses](docs/CONDITIONING_AT_ZERO.md) | PROB-11 | [Cofinal approaches](LocaleLean/Integration/ConditioningAtZero.lean) yield opposite bets. [Finite prices](LocaleLean/Integration/StrictPrices.lean) can pass any preannounced countable list while admitting arbitrarily cheap partitions of certainty. |
| PROB-14 | Signed Radon–Nikodým theorem | Done for finite laws on fitted σ-frames | L1-01, PROB-05 | [Change of law](docs/CHANGE_OF_LAW.md) and [density criterion](LocaleLean/Integration/RadonNikodym.lean) identify precisely the nullity condition and require no filtration. |
| PROB-15 | Strong law and incompatible priors | Done for i.i.d. coin laws | PROB-10, PROB-11 | [Coin frequencies](docs/COIN_FREQUENCIES.md) separate recurrence, nullity and local deadlines. [All interior biases](LocaleLean/Integration/SharedSurvivors.lean) share disjoint nonempty null parts outside the smallest dense part. |
| PROB-16 | Isolating exceptions | Done on finite faithful fitted bases generated by clopens, with separate weaker hypotheses | PROB-10, PROB-11 | [Exact exceptions](docs/EXACT_EXCEPTIONS.md) are precisely the null $G_\delta$ sublocales. The smallest dense part on random Cantor space contains no nonempty one. |
| PROB-17 | Individual and joint randomness | Done for independent and copied random fair coins | PROB-03, PROB-11, PRODUCT-01 | [Two streams](docs/JOINT_RANDOMNESS.md) give a closed null copy of the coin locale, measured comparisons with the ordinary square, a total first disagreement and an oscillating parity price. |
| PROB-18 | Limits along reports of vanishing mass | Done under the [partition and generation hypotheses](docs/LIMITING_PRICES.md), weaker hypotheses for oscillation | PROB-13, PROB-17 | [Adherence](LocaleLean/Integration/Adherence.lean) characterizes which laws can be imitated on all fixed clopens. [A cheap open bet](LocaleLean/Integration/OpenOscillation.lean) must have large price swings on every such approach. |
| PROB-19 | Sequential limits of clopen prices | Done on clopen-generated σ-frames, with countable imitation on the random fair coin | PROB-13, PROB-18 | [Convergence on all clopens](docs/COUNTABLE_TESTS.md) forces a unique law. [Waiting-time bets](LocaleLean/Integration/WaitingPrices.lean) exhibit arbitrary binary patterns after imitation of any countable list. |
| PROB-20 | Local Cauchy criterion and precision | Done for L¹-bounded martingales on finite fitted bases with finite faithful fitted observers | PROB-10 | [Swing bounds](LocaleLean/Integration/CauchyCriterion.lean) characterize convergence to a continuous version at each accuracy. In the [reversing-stake game](docs/LOCAL_CONVERGENCE.md) finite binary answers cannot supply a common cover, while an integer with arbitrarily small mean can. |
| PROB-21 | Reconstruction from nulls | Done for the random coin, with a general criterion for fitted logics | PROB-11, PROB-16 | [Several reconstructions](docs/RECONSTRUCTION_GUIDE.md) recover all regions. [Selection](docs/NULL_CRITERION.md) and [detection](docs/DETECTION_THRESHOLD.md) isolate different obstructions. |
| PROB-22 | Recognition of observable opens | Done for arbitrary presentations, with several sufficient markings | PROB-21 | [All logics](docs/ALL_LOGICS.md) and [one symmetry](docs/SHIFT_RECONSTRUCTION.md) distinguish classification from recovery of a specified presentation. |
| PROB-23 | Maps on nulls and regions | Done for coin exceptions, with a general partition theorem | PROB-21, PROB-22 | [Extension](docs/NULL_MAPS.md), [piecewise locale maps](docs/PIECEWISE_MAPS.md) and [ordinary stream representatives](docs/STREAM_SYMMETRIES.md). |
| PROB-24 | Regions and prices | Finite extension criteria and reconstruction theorems | PROB-02, PROB-14 | [Boolean price](docs/BOOLEAN_EXTENSION.md), [uniqueness](docs/COUNTABLE_EXTENSION.md), [mixtures](docs/MIXTURE_RECONSTRUCTION.md) and [adding laws](docs/ADDITION_RECONSTRUCTION.md). |
| PROB-25 | Beyond countable bases | Representation for all regular pointless logics with a faithful probability | PROB-21, PROB-22 | [Measured copies of the coin](docs/COIN_COPIES.md), [diagram recognition](docs/DIAGRAM_RECOGNITION.md) and [classification of objects and maps by monoid actions](docs/COPY_ACTIONS.md). |
| PROB-26 | Disappearance under changes of observations | Recognition of survivors for fitted logics, sharp query bound on the coin | PROB-21, PROB-23 | [Survivors](docs/SURVIVAL.md) determine the comparison on nulls. [Continuum many queries](docs/DISAPPEARANCE_TESTS.md) are necessary even adaptively. [Faithful targets](docs/FAITHFUL_OBSTRUCTION.md) impose a further sharp countability restriction. |
| PROB-27 | Intervals and their laws | Characterizations of region lattices, copies of the coin and normalized prices | PROB-21, PROB-24 | [Presentation](docs/INTERVALS.md), [relative nulls](docs/RELATIVE_NULLS.md) and [law descent](docs/QUOTIENT_LAWS.md). |
| PROB-28 | Reconstruction from dense nulls | Recovery and unique extension from dense exact exceptions | PROB-21, PROB-27 | [The smallest dense sublocale and the entire lattice](docs/DENSE_RECONSTRUCTION.md) from three order constructions. |
| PROB-29 | Reconstruction from Boolean sublocales | Recovery of the observable logic and all isomorphisms | PROB-21, PROB-22 | [One symmetric relation](docs/BOOLEAN_RECONSTRUCTION.md) on the coin. The Boolean null order also recovers the logic on the join of nulls in the mixed case. |
| PROB-30 | Internal rarity | Reconstruction for rare countable meets of regular regions without a law | PROB-21 | [Closed cuts](docs/RARE_BRANCHING.md), [internal recovery](docs/INTERNAL_RARITY.md), [strict hierarchy](docs/OVERLAP_HIERARCHY.md) and [lower presentations](docs/LOWER_PRESENTATIONS.md). |
| PROB-31 | Upper intervals and their markings | Classification of markings, prices and liftable isomorphisms | PROB-27, PROB-28 | [Recognition](docs/UPPER_MARKINGS.md), [extension criterion](docs/UPPER_EXTENSIONS.md), [boundary twins](docs/BOUNDARY_TWINS.md) and [maximal diversity](docs/MANY_UPPER_INTERVALS.md). |
| PROB-32 | Cardinality of a test description | Intrinsic computation and realization up to the continuum | PROB-27, PROB-30 | [Two counts](docs/TEST_SPECTRUM.md) and [products in nulls](docs/NULL_PRODUCTS.md) with prescribed test bounds. |
| PROB-33 | Implication between simultaneous randomness requirements | Done for finite laws on Cantor space and fitted bases with principal σ-ideals | BASE-01–02 | [CommonSupport](LocaleLean/Integration/CommonSupport.lean) tests all closed restrictions. [ClearDecomposition](LocaleLean/Congruence/ClearDecomposition.lean) gives the saturated ideal test on arbitrary σ-frames. |
| PROB-34 | Separating frequency recurrence from randomness | Done for all interior Bernoulli biases | PROB-15, PROB-33 | [BiasSeparation](LocaleLean/Integration/BiasSeparation.lean) embeds the reverse powerset of the open unit interval. Each omitted bias has a disjoint null witness revisiting every interior bias. |
| PROB-35 | Empty divergence and local deadlines | Done on the random fair coin | PROB-20 | [DelayedBet](LocaleLean/Integration/DelayedBet.lean) characterizes full conditioning using just martingales that change at most once. |
| PROB-36 | Proper learning under misspecification | Done for dense classes of interior Bernoulli biases | PROB-34 | [Learning](LocaleLean/Integration/Learning.lean) and [Misspecification](LocaleLean/Integration/Misspecification.lean) give uniform pricing under common settlement deadlines, a fixed separating alarm, the mass of the model join and local convergence on a refined cover. |
| PROB-37 | Diagnosing model membership | Done for arbitrary classes of interior Bernoulli biases | PROB-36 | [ModelTests](LocaleLean/Integration/ModelTests.lean) characterizes almost sure stabilization and eventual advantage. [FrequencyRate](LocaleLean/Integration/FrequencyRate.lean) supplies one sampling schedule. Wrong answers can recur on a [dense null part](docs/MISSPECIFIED_LEARNING.md) after almost sure success. |
| CONSTR-01 | Constructive audit and redesign | First part done | Existing proofs and axiom audits | [Audit and results](docs/CONSTRUCTIVE.md): covering law, zero-one law by strategies, Kolmogorov's law and pointless fair coins without choice; exact price of the classical forms; joins in quotients: free with canonical representatives, a completed quotient in general, equivalent to countable multiple choice. Fittedness of the coin frame is Kripke's schema, and holds outright with listed opens, where the full zero-one law is Markov's principle. The coin space, its law and its random part agree with Cantor space; opens are determined by sequences iff the fan theorem holds. Hewitt–Savage and the laws for the one-sided and two-sided shifts, for arbitrary regions, hold without choice, also for coins with any bias given by its binary digits. The law also holds for infinite measures, by strategies that start in parts of bounded measure. Gluing null regions costs exactly finite multiple choice. Poincaré's recurrence theorem holds for opens on the whole random part. Open: moving the library to these quotients, the zero-one law for one recurrent map of an infinite space, removing `propext`. |
| PRODUCT-01 | Product valuations and Tonelli | Done for nonnegative lower functions | σ-frame tensor, horizontal integration | [Product](LocaleLean/Integration/Product.lean) gives existence, uniqueness and independent densities. [Tonelli](LocaleLean/Integration/Tonelli.lean) proves both iterated integrals agree with the product integral without σ-finiteness. [Two coin streams](LocaleLean/Integration/TonelliCantor.lean) give 5/6 without points. |
| PRODUCT-02 | Signed Fubini | Done for integrable differences and absolutely integrable pointfree real functions | PRODUCT-01, random quotient for the finite fitted comparison | [Fubini](LocaleLean/Integration/Fubini.lean) and [FubiniContinuous](LocaleLean/Integration/FubiniContinuous.lean) prove order exchange and nullity of exceptional sections. [The coin game](LocaleLean/Integration/FubiniCantor.lean) proves both inner parts diverge at all tails and the exceptional sublocale disappears on the random quotient. |
| PRODUCT-03 | Continuous representatives on Ran | Done for finite fitted bases | PRODUCT-02 | [Criteria and uniqueness](LocaleLean/Integration/Representative.lean) via [separated cuts](LocaleLean/LowerReals/Realization.lean). [First-head game](LocaleLean/Integration/FirstHeadRepresentative.lean) gives a continuous representative. [Rare blocks](LocaleLean/Integration/UnboundedSections.lean) refute both automatic local boundedness and sufficiency of a bound alone. |
| PRODUCT-04 | Closed prizes and sampled indicators | Done | PRODUCT-03 | [ClosedDensity](LocaleLean/Integration/ClosedDensity.lean) characterizes lower densities of closed restrictions. [NoAlarm](LocaleLean/Integration/NoAlarm.lean) and [RandomTicket](LocaleLean/Integration/RandomTicket.lean) prove that the infimum expected loss among continuous games matching a prize can be zero and unattained. |
| PRODUCT-05 | Converse Fubini and game costs | Done on clopen-generated bases with a geometric auxiliary draw | PRODUCT-02, L1-01 | [ConverseFubini](LocaleLean/Integration/ConverseFubini.lean) proves continuous realization, the infimum formula and equality of open balls under partial integration. [L1Cantor](LocaleLean/Integration/L1Cantor.lean) proves sharpness for the no-alarm prize. |

### Observer and task results

| Area | Checked boundary |
|---|---|
| [Local certification](docs/ANSWER_TABLES.md) | Exact answer families, arbitrary binary menus and increasing covers have distinct promotion criteria. |
| [Fitted observers](docs/OBSERVER_LATTICE.md) | Complete lattice over a fixed base, forced reports and a criterion for the least solution to any hereditary event task. |
| [Generating reports](docs/PRICE_OBSERVERS.md) | Greatest price and decision parts, and characterization of a single positive observation. |
| [Solution order](docs/SOLUTION_ORDER.md) | The reversing stake has no minimal solution. Other tasks have [incomparable minimal refinements](docs/MINIMAL_OBSERVERS.md). |
| [Task space](docs/TASK_LOCALE.md) | Implication, recovery of the observer by binary menus and an exact criterion for preservation of arbitrary joins. |
| [Observation maps](docs/CONDITIONING_STAGES.md) | Conditional towers, determining maps, interval of future observers and two-stage price requests. |

### Random-quotient milestones

| ID | Feature | Status / size | Depends on | Completion criterion |
|---|---|---|---|---|
| PROB-01A | Compatible valuation on the random quotient | Done | BASE-01–02; finite valuation and fitted source for the random specialization | [QuotientValuation.lean](LocaleLean/Measure/QuotientValuation.lean): `descend`, uniqueness, `exists_descend_iff`, preservation of mass/finiteness/probability. [RandomQuotient.lean](LocaleLean/Measure/RandomQuotient.lean): `quotientValuation`, preservation on representatives, faithfulness, zero iff bottom, and nontriviality for positive total mass. No fittedness assumption on the quotient and no use of spatial points. |
| PROB-01B | Simple integral preservation on the quotient | Done (conditional random specialization) | PROB-01A, INT-01–08 | [Pullback.lean](LocaleLean/Integration/Pullback.lean) proves simplicity, nonnegative integral and signed integral preservation for any measure-preserving σ-frame map, with no finite-mass assumption. Absolute integrability is equivalent for a source simple function. [RandomQuotient.lean](LocaleLean/Integration/RandomQuotient.lean) specializes to a finite valuation and fitted source. Concrete Cantor application is completed in PROB-01D. |
| PROB-01C | Expectation preservation beyond simples | Done (uniform simple limits; probability valuations) | PROB-01B, APP-02B, APP-04 | [Uniform.lean](LocaleLean/Integration/Uniform.lean) defines intrinsic `uniformIntegral`, proves existence, independence of all analytic uniform simple approximations, agreement on simples, and map preservation. [RandomCantorContinuous.lean](LocaleLean/Integration/RandomCantorContinuous.lean) proves continuous Cantor expectation preservation, dependence only on the quotient function, convergence for arbitrary quotient simple approximations, real linearity and prefix-table error bounds. Approximation for all quotient functions remains open. See PROB-01E for lower integral comparison. |
| PROB-01D | Concrete random-quotient integration example | Done (Cantor) | PROB-01A–B; regularity | [Fitted.lean](LocaleLean/Fitted.lean) proves the closed-to-general fittedness criterion; [Regularity.lean](LocaleLean/Regularity.lean) gives `isFitted_opens` for regular second-countable spaces. [RandomCantor.lean](LocaleLean/Integration/RandomCantor.lean) constructs the faithful probability valuation, proves quotient nontriviality, and preserves nonnegative simple integrals and signed expectations. Cylinder probabilities, rational prefix payoff averages, heads counts and centered flips are instantiated without extra fittedness hypotheses. |
| PROB-01E | Uniform/lower integral comparison | Done | PROB-01C, GEN-01–02 | [UniformLower.lean](LocaleLean/Integration/UniformLower.lean) proves agreement and transport on the common nonnegative domain for probability valuations. [RandomCantorContinuous.lean](LocaleLean/Integration/RandomCantorContinuous.lean) gives `random_lowerIntegral_eq_continuousExpectation`. |
| PROB-01F | A quotient clopen without a clopen lift | Done | PROB-01D, BASE-04 | [RandomCantorPoint.lean](LocaleLean/Integration/RandomCantorPoint.lean) proves `randomOpens_no_points`. [FirstHeads.lean](LocaleLean/Integration/FirstHeads.lean) proves complementarity, the 2/3 expectation and `randomOddHeads_no_lift`. |

### Completion milestones

| ID | Feature | Status / size | Depends on | Completion criterion |
|---|---|---|---|---|
| L1-01A | Integral distance and the zero-distance quotient | Done | PRODUCT-02, INT-08 | [L1Norm](LocaleLean/Integration/L1Norm.lean) and [L1Representation](LocaleLean/Integration/L1Representation.lean) give the subgroup of table classes, rational operations and the exact integral-distance formula. |
| L1-01B | Completion and extension of the integral | Done on clopen-generated σ-frames | L1-01A | [L1Complete](LocaleLean/Integration/L1Complete.lean) proves completeness for any σ-valuation. [ClopenSeries](LocaleLean/Integration/ClopenSeries.lean) yields density, the completion isometry and uniqueness of continuous extensions when opens are countable joins of clopens. |
| L1-01C | Real scalars and interpretation of completed elements | Done intrinsically | L1-01B | [L1Space](LocaleLean/Integration/L1Space.lean) gives the real Banach structure and linear contractions. [L1Random](LocaleLean/Integration/L1Random.lean) gives the onto linear isometry for finite valuations on fitted bases. [L1Tests](LocaleLean/Integration/L1Tests.lean) recovers the norm from opens on clopen-generated bases. Spatial comparison remains separate. |

These are branching choices, not a mandatory sequence. A Cantor comparison can be
useful before full extended reals; an `L1` completion need not wait for a pointwise
representation of every limit; the sublocale bridge can be investigated immediately.

## Independent proof-gap lane

The three placeholders present at `64b18c4` have been removed.
One purported result required a change of statement.

| ID | Original gap | Resolution |
|---|---|---|
| GAP-01 | Unconditional `pullback_sup` | Proved by decomposing into closed and open generators. See [PullbackSublocale](LocaleLean/PullbackSublocale.lean), including composition, identity and uniqueness from the action on opens. |
| GAP-02 | `inf_completelyBelow_of_completelyBelow` | False with the old premises, as is `inf_completelyBelow_left`. Take both lower arguments equal to the middle of a [three-element chain](LocaleLean/SigmaFrame/RegularCounterexample.lean) and the upper argument equal to the top. [Regular](LocaleLean/SigmaFrame/Regular.lean) now requires a complemented restricting element and proves the converse in `CompletelyBelow.inf_preserves_iff`. |
| GAP-03 | Complete regularity of the cozero σ-frame | Proved for any σ-frame in [Cozero](LocaleLean/SigmaFrame/Cozero.lean). See also [cozero price scales](LocaleLean/LowerReals/Cozero.lean). |
| GAP-04 | Axiom coverage | After `lake build` run `lake env lean scripts/CheckAxioms.lean`. Allowed dependencies are `propext`, `Classical.choice` and `Quot.sound`. |

## At-a-glance dependency sketches

Solid arrows summarize proposed prerequisites; dotted arrows mark helpful input
or an optional route. These omit qualifications recorded in the tables.

Completed concrete development:

```mermaid
flowchart LR
  Simple[Simple integration] --> Lower[Lower integral and simple agreement]
  Simple --> Cantor[Cylinder expectations]
  Cantor --> Approx[Uniform Cantor approximation]
  Approx --> Expectation[Continuous expectation]
  Simple --> Comparison[Classical comparison on Cantor space]
  Approx --> Comparison
  Expectation --> Comparison
  Lower --> Comparison
  Comparison --> Spatial[Spatial GEN-03–05]
```

Candidate next developments:

```mermaid
flowchart TD
  API[API-01/02: public interfaces] -.-> Quotient[PROB-01A completed: quotient valuation]
  Pairing[ARCH-02: measure/function pairing] -.-> Quotient
  Pairing --> Bridge[BRIDGE-01: outer-measure integration]
  Quotient --> Transfer[PROB-01B completed: simple integral preservation]
  Transfer --> Random[PROB-01C completed: uniform expectation preservation]
  Random --> Agreement[PROB-01E completed: uniform and lower comparison]
  Quotient --> First[PROB-01F completed: first heads]
  Distance[L1-01A: integral-distance quotient] --> Completion[L1-01B/C: completion and real scalars]
  Completion -.-> Random
  Choice[ARCH-04: lower-real design] --> Values[LREAL-01: values and presentation]
  Values --> Functions[LREAL-02: functions and limits]
  Functions --> LowerIntegration[LREAL-03: integration and compatibility]
  Values -.-> Outputs[LREAL-04: optional lower-real outputs]
  LowerIntegration -.-> Random
  Functions --> Structure[APP-03: approximation by open steps]
  LowerIntegration --> Increasing[GEN-03G completed: monotone convergence]
  Increasing --> General[GEN-04G completed: additivity]
  Structure --> General
  General --> Density[LREAL-05 completed: change of density]
  General --> Signed[GEN-05G: Fatou and signed convergence]
  Gaps[GAP-04: dependency audit] -.-> Quotient
  Gaps -.-> Structure
```
