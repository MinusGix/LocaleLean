# Feature tracker and dependency order

Updated: 2026-09-06.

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

The recent integration theorems have been axiom-audited without `sorryAx` dependencies.
“Done” for the foundations does not mean the entire repository is gap-free: see the
independent proof-gap lane below. Arbitrary-locale integrand convergence and transport
of the outer measure to the dual function target remain outside the completed scope;
the later tables record the completed spatial convergence results.

## Recommended sequence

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
expectation. This does not identify the quotient lower integral or assert that
all quotient functions are uniformly simple-approximable.

1. **PROB-01E:** compare the uniform integral with the nonnegative lower integral
   on their common domain, then specialize to the random Cantor quotient. This
   should connect the two existing integration interfaces without requiring all
   quotient simples to lift. **ARCH-02** remains a separate outer-measure/order-dual
   question.
2. **ARCH-04 / LREAL-01** can be investigated alongside the quotient work: choose
   the meaning and scope of lower reals, with a small presentation and embedding
   milestone before committing to an integration architecture.
3. Use that evidence to choose the next substantial branch: **PROB-01E** for
   the uniform/lower-integral comparison; **L1-01A–C** for completion in
   integral distance; or **LREAL-02/03, APP-03 and GEN-03G–05G** for integration
   and convergence under explicit pointfree structural hypotheses.
4. **EX-01** is a useful independent example. Revisit **GAP-04** when a selected
   theorem meets an existing proof gap. Broader classical comparison remains an
   alternative once its space, measure and function class are chosen.

This ordering is provisional. Lower reals are a newly prioritized architectural
candidate, not an instruction to replace the current reals or integral outputs.
The quotient, completion and lower-real routes may ultimately cooperate.

## Strategic targets and tradeoffs

| Target | Why pursue it | First observable payoff | Main unresolved issue |
|---|---|---|---|
| Expectation on random locales | Connect the integration development with the project's original randomness theory | Restricting an integrable rational simple function to a random quotient preserves its integral | Construct and verify a compatible quotient valuation; state all fittedness, finiteness and descent hypotheses |
| Completion in integral distance | Admit limits without first representing every limit as a pointfree real function | A complete space obtained from simples modulo zero integral distance, with an extended integral | Scalar extension, interpretation of zero distance, and identification with a function space are separate proofs |
| Structural pointfree convergence | Extend the theory beyond its current spatial comparison | An additivity or monotone-convergence theorem with explicit sufficient hypotheses, plus an important verified instance | Enough approximants, a valid function-limit construction, and valuation continuity must fit together |
| Lower-real functions | Explore one-sided information and approximation from below as a function architecture | A lower-real target, embedding of suitable existing functions, and a proved increasing-limit construction | The presentation, endpoints, available arithmetic and integration family need decisions; signed theory needs additional structure |

The random-locale target is particularly distinctive: the repo already proves
full-measure properties of `Ran(μ)` and excludes ordinary points in the Cantor
and Lebesgue examples. Preserving integrals there would connect those results to
expectation. It is a proposed theorem, not a consequence already obtained from
pointlessness or full measure alone.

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
| ARCH-01 | Which functions can our simple functions approximate? | Done (concrete target) | INT-01–04; APP-01 | [Decision](docs/decisions/CANTOR_APPROXIMATION.md): continuous real-valued functions on Cantor space, uniformly approximated by rational prefix payoffs; pointfree error expressed with `AnLE'`. General structural hypotheses remain APP-03. This selects statements; it does not prove approximation. |
| ARCH-02 | How does the existing sublocale measure pair with the function target? | Decision / ? | BASE-01–03, INT-05–06 | Specify the measure domain, function codomain, complement convention, and required construction. A theorem or a demonstrated obstruction is a useful result. |
| ARCH-03 | What is the first function-limit construction? | Done (concrete scope); general decision remains | BASE-03, ARCH-01, APP-04; ARCH-04 helpful | [Decision](docs/decisions/SPATIAL_CONVERGENCE.md): evaluated almost-everywhere limits supplied as continuous Cantor functions; finite Borel measures. General choice remains among a lower-real target, structural limits in an appropriate real-function class, and completion in integral distance. Each requires its own interpretation and comparison. |
| ARCH-04 | Which lower reals, and in which role? | Decision / ? | BASE-03, GEN-01; ARCH-01–03 as context | Specify value domain versus pointfree function target versus valuation/integral output. Choose signed or nonnegative range, inclusion of infinities, cut/presentation axioms, and required countable or directed suprema. Record the relation to the existing `Reals`, `ℝ≥0∞`, and clopen-simple approximation family before implementing a broad replacement. |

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
| APP-03 | Approximation on a general target class | Planned / L–? | ARCH-01; ARCH-03 if limits must be constructed | Construct increasing nonnegative simple approximants under explicit structural hypotheses and prove their supremum is the intended function. APP-02 is helpful evidence, not a logical prerequisite. |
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
| GEN-03G | General-locale integrand convergence | Planned / L–? | APP-03 or an explicitly justified alternative family, general ARCH-03; LREAL-02/03 if selected | Choose a function class and prove sufficient approximation/continuity hypotheses, then monotone convergence without the concrete spatial comparison. Verify an important instance of those hypotheses; do not merely assume the desired convergence conclusion. |
| GEN-04G | General-locale additivity and indefinite valuation | Planned / L–? | GEN-03G or alternate structural hypotheses; GEN-01–02 or LREAL-03 as appropriate | Prove nonnegative additivity and region continuity under explicit approximation and valuation compatibility assumptions; verify a substantive model and record which integral construction is used. |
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

## Lower reals: a candidate architecture

The suggested first investigation is nonnegative lower-real functions with a
possible `+∞` value, but ARCH-04 must record the choice. The underlying idea is to
retain evidence of `q < f` for rational thresholds, without requiring matching
upper-cut information. In the current real presentation these threshold opens
are named **`upperRay q`**; “lower real” must not be confused with `lowerRay q`,
which expresses `f < q`.

[Point.lean](LocaleLean/Reals/Point.lean) already has `Reals.lowerCut` for recovering
a classical real from a point of `Reals`. That is supporting infrastructure, not
an implemented lower-real domain or lower-real function target.

| ID | Feature | Status / size | Depends on | Completion criterion |
|---|---|---|---|---|
| LREAL-01 | Lower-real values and presentation | Planned / M–L | ARCH-04 | Implement the selected rounded lower-cut domain and/or σ-frame presentation, with rational constants, order, chosen endpoint conventions and the specified increasing/directed joins. Prove how existing real values embed or compare; state the use of classical principles. |
| LREAL-02 | Pointfree lower-real functions and limits | Planned / M–L | LREAL-01, general ARCH-03 | Define the function target using the chosen presentation or equivalent threshold-open data. Prove an embedding of suitable existing `C X` functions, its order behavior, and the selected countable increasing-limit theorem. Give a spatial lower-semicontinuous interpretation as a comparison target. |
| LREAL-03 | Integration for lower-real functions | Planned / L–? | LREAL-02, BASE-02; ARCH-01 for approximation choice | Choose an integration family compatible with threshold opens, potentially using open indicators in the new target. Prove normalization, monotonicity, justified simple agreement and then selected continuity/additivity laws with explicit hypotheses. Establish compatibility with the current lower integral only where its clopen approximants are adequate. |
| LREAL-04 | Lower-real-valued valuations or integral outputs | Exploratory / L–? | ARCH-04, LREAL-01; CONSTR-01 helpful | Decide whether one-sided value information is needed in the output as well as the integrand. If selected, specify valuation axioms and operations and prove a comparison with the existing `ℝ≥0∞`-valued theory. No output migration is currently required. |

Important boundaries for this branch:

- **More functions does not imply more clopen cells.** A new lower-real target
  alone does not repair the old approximation obstruction on connected spaces.
  If we introduce open indicators or another family, its integral and compatibility
  with the old clopen-simple construction require proofs.
- **The current `lowerIntegral` is a construction, not a lower-real function type.**
  Its inputs are still `C X`; its output is already `ℝ≥0∞`. The word “lower” in its
  name does not settle ARCH-04 or implement LREAL-01–04.
- **Endpoint conventions matter.** In a cut model, requiring inhabited or proper
  cuts changes which infinities are admitted. Nonnegative lower reals need their
  own range convention; choose the smallest domain supporting the target theorem.
- **Specify the joins actually needed.** Countable increasing joins may suffice
  for the first σ-locale theorem; arbitrary directed completeness is a separate
  requirement. Prove the target's presentation relations survive the construction.
- **Signed arithmetic is additional work.** Lower information alone does not
  supply general subtraction, absolute-value distances, or a signed dominated
  convergence theorem. Record what extra upper information, finiteness, or
  completion is needed before connecting this branch to GEN-05G.
- **Constructive benefit needs an audit.** A one-sided presentation is a promising
  design option; it does not itself remove the existing uses of classical choice.

## Larger branches and their payoffs

| ID | Branch | Status / size | Starting dependencies | First milestone / tradeoff |
|---|---|---|---|---|
| BRIDGE-01 | Integrate with the existing outer measure on sublocales | Planned / L–? | ARCH-02, BASE-02, INT-01–07 | Connect the finite integral to the chosen sublocale interpretation. Prioritizes the project's original measure/randomness direction. |
| EXT-01 | Pointfree extended reals | Exploratory / L | BASE-03, ARCH-03; ARCH-04 to compare alternatives | Build a two-sided extended-real presentation and a precise comparison with finite reals; then construct selected limits. Compare its extra arithmetic and endpoint obligations with the narrower lower-real route. Not a prerequisite for every bounded theorem. |
| COMP-01 | Classical comparison | Done (finite-measure Cantor model); broader scope exploratory | INT-04–08, APP-02, APP-04 | [CantorComparison.lean](LocaleLean/Integration/CantorComparison.lean) compares signed/nonnegative simples and nonnegative continuous lower integrals for any finite Borel measure on Cantor space; fair-coin continuous expectation also agrees. Other spaces, infinite measures and broader measurable function targets remain separate. |
| PROB-01 | Expectations on random locales | Done for transported continuous Cantor functions; broader scope planned | PROB-01A–E | Parent target: connect `Ran(μ)` with integration, first preserving rational simple integrals under the quotient and then extending the result under explicit hypotheses. The broad outer-measure bridge is helpful but not assumed to be the only route. |
| L1-01 | Complete integrable simples in integral distance | Planned / L | L1-01A–C | Parent target: quotient zero-distance simples, complete, and extend the integral. Start with rational linear structure; real scalars and identification with a function space are explicit additional milestones. This route need not first represent every limit as a pointfree real function. |
| CONSTR-01 | Constructive audit and redesign | Exploratory / ? | Existing proofs and axiom audits | Identify essential uses of classical choice and the real-number infrastructure; choose one statement to reformulate constructively. This may change representations and output-number types. |
| PRODUCT-01 | Product valuations and Fubini | Exploratory / L–? | BASE-01 tensor machinery, BASE-02, selected integration model | Start with a product valuation and finite rectangle/simple identities; general Fubini needs further convergence results. |

### Random-quotient milestones

| ID | Feature | Status / size | Depends on | Completion criterion |
|---|---|---|---|---|
| PROB-01A | Compatible valuation on the random quotient | Done | BASE-01–02; finite valuation and fitted source for the random specialization | [QuotientValuation.lean](LocaleLean/Measure/QuotientValuation.lean): `descend`, uniqueness, `exists_descend_iff`, preservation of mass/finiteness/probability. [RandomQuotient.lean](LocaleLean/Measure/RandomQuotient.lean): `quotientValuation`, preservation on representatives, faithfulness, zero iff bottom, and nontriviality for positive total mass. No fittedness assumption on the quotient and no use of spatial points. |
| PROB-01B | Simple integral preservation on the quotient | Done (conditional random specialization) | PROB-01A, INT-01–08 | [Pullback.lean](LocaleLean/Integration/Pullback.lean) proves simplicity, nonnegative integral and signed integral preservation for any measure-preserving σ-frame map, with no finite-mass assumption. Absolute integrability is equivalent for a source simple function. [RandomQuotient.lean](LocaleLean/Integration/RandomQuotient.lean) specializes to a finite valuation and fitted source. Concrete Cantor application is completed in PROB-01D. |
| PROB-01C | Expectation preservation beyond simples | Done (uniform simple limits; probability valuations) | PROB-01B, APP-02B, APP-04 | [Uniform.lean](LocaleLean/Integration/Uniform.lean) defines intrinsic `uniformIntegral`, proves existence, independence of all analytic uniform simple approximations, agreement on simples, and map preservation. [RandomCantorContinuous.lean](LocaleLean/Integration/RandomCantorContinuous.lean) proves continuous Cantor expectation preservation, dependence only on the quotient function, convergence for arbitrary quotient simple approximations, real linearity and prefix-table error bounds. No assertion of approximation for all quotient functions or equality with its lower integral. |
| PROB-01D | Concrete random-quotient integration example | Done (Cantor) | PROB-01A–B; regularity | [Fitted.lean](LocaleLean/Fitted.lean) proves the closed-to-general fittedness criterion; [Regularity.lean](LocaleLean/Regularity.lean) gives `isFitted_opens` for regular second-countable spaces. [RandomCantor.lean](LocaleLean/Integration/RandomCantor.lean) constructs the faithful probability valuation, proves quotient nontriviality, and preserves nonnegative simple integrals and signed expectations. Cylinder probabilities, rational prefix payoff averages, heads counts and centered flips are instantiated without extra fittedness hypotheses. |
| PROB-01E | Uniform/lower integral comparison | Ready / M | PROB-01C, GEN-01–02 | For nonnegative uniformly simple-approximable functions under probability valuations, identify `lowerIntegral` with `ENNReal.ofReal uniformIntegral`; specialize to transported continuous Cantor functions. Prove both inequalities, accounting for arbitrary simple minorants on the target. |

### Completion milestones

| ID | Feature | Status / size | Depends on | Completion criterion |
|---|---|---|---|---|
| L1-01A | Integral distance and the zero-distance quotient | Ready / M | FIN-01, INT-08 | Bundle integrable rational simples; prove pseudometric laws for `d(f,g) = ∫ abs(f-g)` and well-defined rational linear operations and integral on the quotient. Prove any identification with a.e. equality separately. |
| L1-01B | Completion and extension of the integral | Planned / M–L | L1-01A | Complete the separated metric space, extend the integral by continuity, and prove agreement and uniqueness. State what algebraic structure extends without assuming a pointwise representative for each limit. |
| L1-01C | Real scalars and interpretation of completed elements | Planned / L–? | L1-01B; COMP-01 or PROB-01 as appropriate | Extend rational scalars to real scalars and prove the normed-space laws. Separately choose and prove a classical `L¹` comparison or an interpretation on a random locale; completion alone supplies neither. |

These are branching choices, not a mandatory sequence. A Cantor comparison can be
useful before full extended reals; an `L1` completion need not wait for a pointwise
representation of every limit; the sublocale bridge can be investigated immediately.

## Independent proof-gap lane

The three gaps below predate the recent integration work. They are not blanket
prerequisites: prioritize them when they obstruct a selected target, following
actual theorem dependencies and axiom audits. GAP-04 records that triage task.

| ID | Existing gap | Status | Location |
|---|---|---|---|
| GAP-01 | Unconditional `pullback_sup` | Planned | [PullbackSublocale.lean](LocaleLean/PullbackSublocale.lean) |
| GAP-02 | `inf_completelyBelow_of_completelyBelow` | Planned | [Regular.lean](LocaleLean/SigmaFrame/Regular.lean) |
| GAP-03 | Complete regularity of the cozero σ-frame | Planned | [Cozero.lean](LocaleLean/SigmaFrame/Cozero.lean); inspect its dependence on GAP-02 |
| GAP-04 | Audit gaps against the selected next theorem | Ready | PROB-01A is axiom-audited without `sorryAx`; none of GAP-01–03 is required for its conditional theorem. PROB-01B is also audited without `sorryAx`. PROB-01D discharges Cantor fittedness; PROB-01C supplies the uniform extension. Both are audited without `sorryAx`, avoiding GAP-01–03. Prioritize the narrowest justified repair when an actual dependency blocks the target. |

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
  Distance[L1-01A: integral-distance quotient] --> Completion[L1-01B/C: completion and real scalars]
  Completion -.-> Random
  Choice[ARCH-04: lower-real design] --> Values[LREAL-01: values and presentation]
  Values --> Functions[LREAL-02: functions and limits]
  Functions --> LowerIntegration[LREAL-03: integration and compatibility]
  Values -.-> Outputs[LREAL-04: optional lower-real outputs]
  LowerIntegration -.-> Random
  Functions -.-> Structure[APP-03 and general ARCH-03: structural hypotheses]
  Structure --> General[GEN-03G–05G: general-locale convergence]
  LowerIntegration -.-> General
  Gaps[GAP-04: dependency audit] -.-> Quotient
  Gaps -.-> Structure
```
