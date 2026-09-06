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
independent proof-gap lane below. Neither general-function convergence nor transport
of the outer measure to the dual function target is part of the completed scope.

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

1. **ARCH-02:** resolve the sublocale measure/function pairing to return to the
   project's original measure-and-randomness target.
2. **APP-03 and GEN-03G–05G:** choose structural approximation and limit hypotheses
   for a general locale theorem. The spatial results do not discharge this lane.
3. Alternatively, extend the concrete comparison to other spaces or broader
   measurable function classes; split COMP-01 further once the target is chosen.

This order prioritizes a useful model and an explicit approximation statement before
committing to the broadest general-function architecture. FIN-03 and the larger
branches are optional; they need not delay that milestone.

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
| ARCH-03 | What is the first function-limit construction? | Done (concrete scope); general decision remains | BASE-03, ARCH-01, APP-04 | [Decision](docs/decisions/SPATIAL_CONVERGENCE.md): evaluated almost-everywhere limits supplied as continuous Cantor functions; finite Borel measures. No arbitrary frame-hom supremum or extended-real function construction. General limits remain GEN-03G inputs. |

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
| GEN-03G | General-locale integrand convergence | Planned / L–? | APP-03, general ARCH-03, GEN-01–02 | Choose and construct a suitable class of function limits, then prove monotone convergence without relying on the concrete spatial comparison. |
| GEN-04G | General-locale additivity and indefinite valuation | Planned / L–? | GEN-03G or alternate structural hypotheses, GEN-01–02 | Prove nonnegative additivity and region continuity under explicit approximation and valuation compatibility assumptions. |
| GEN-05G | General-locale Fatou and signed convergence | Planned / L–? | GEN-03G, GEN-04G, general limit architecture | Extend Fatou, signed integration and dominated convergence to the chosen general function class. The spatial results do not settle these hypotheses. |

Important distinctions:

- **An infinite integral value already exists in the current API.** Extended-real
  *functions* are a separate issue. GEN-01 can return infinity without building them.
- INT-06 proves continuity when the **region varies and the simple integrand stays
  fixed**. GEN-03 varies the integrand and is not already proved.
- The pointwise join of frame-hom values is not in general an analytic supremum of
  real functions. Function limits must respect the ray presentation and analytic order.
- A lower integral can be well-defined and agree on simples while still having too
  few approximants to capture the intended general functions. GEN-02 does not settle ARCH-01.

## Larger branches and their payoffs

| ID | Branch | Status / size | Starting dependencies | First milestone / tradeoff |
|---|---|---|---|---|
| BRIDGE-01 | Integrate with the existing outer measure on sublocales | Planned / L–? | ARCH-02, BASE-02, INT-01–07 | Connect the finite integral to the chosen sublocale interpretation. Prioritizes the project's original measure/randomness direction. |
| EXT-01 | Pointfree extended reals | Exploratory / L | BASE-03, ARCH-03 | Build the extended-real presentation and a precise comparison with finite reals; then construct selected limits. Expect partial arithmetic around infinities. Not a prerequisite for every bounded theorem. |
| COMP-01 | Classical comparison | Done (finite-measure Cantor model); broader scope exploratory | INT-04–08, APP-02, APP-04 | [CantorComparison.lean](LocaleLean/Integration/CantorComparison.lean) compares signed/nonnegative simples and nonnegative continuous lower integrals for any finite Borel measure on Cantor space; fair-coin continuous expectation also agrees. Other spaces, infinite measures and broader measurable function targets remain separate. |
| PROB-01 | Expectations on random locales | Exploratory / L–? | BASE-04, APP-01; possibly BRIDGE-01 | Connect expectation calculations to the existing `Ran(μ)` construction, with explicit transfer statements. Gives a concrete probability application. |
| L1-01 | Complete integrable simples in the integral norm | Exploratory / L | FIN-01, INT-08 | Form the seminorm, quotient zero-distance functions, and complete. Decide how to extend rational scalars to real scalars; identifying the completion with a general function space is additional work. |
| CONSTR-01 | Constructive audit and redesign | Exploratory / ? | Existing proofs and axiom audits | Identify essential uses of classical choice and the real-number infrastructure; choose one statement to reformulate constructively. This may change representations and output-number types. |
| PRODUCT-01 | Product valuations and Fubini | Exploratory / L–? | BASE-01 tensor machinery, BASE-02, selected integration model | Start with a product valuation and finite rectangle/simple identities; general Fubini needs further convergence results. |

These are branching choices, not a mandatory sequence. A Cantor comparison can be
useful before full extended reals; an `L1` completion need not wait for a pointwise
representation of every limit; the sublocale bridge can be investigated immediately.

## Independent proof-gap lane

These predate the recent integration work. They are not blanket prerequisites for
that work; follow actual theorem dependencies and axiom audits.

| ID | Existing gap | Status | Location |
|---|---|---|---|
| GAP-01 | Unconditional `pullback_sup` | Planned | [PullbackSublocale.lean](LocaleLean/PullbackSublocale.lean) |
| GAP-02 | `inf_completelyBelow_of_completelyBelow` | Planned | [Regular.lean](LocaleLean/SigmaFrame/Regular.lean) |
| GAP-03 | Complete regularity of the cozero σ-frame | Planned | [Cozero.lean](LocaleLean/SigmaFrame/Cozero.lean); inspect its dependence on GAP-02 |

## At-a-glance dependency sketch

Solid arrows summarize the proposed prerequisites; dotted arrows mark useful input
or an optional route. The tables carry qualifications omitted from this sketch.

```mermaid
flowchart TD
  Simple[Completed simple integration] --> Finite[FIN-01/02 completed]
  Simple --> Lower[GEN-01/02 completed: lower integral and agreement]
  Simple --> Cantor[APP-01 completed: cylinder expectations]
  Cantor -.-> Choice[ARCH-01 selected: uniform Cantor approximation]
  Choice --> Concrete[APP-02 completed: Cantor approximation]
  Cantor --> Concrete
  Concrete --> Expectation[APP-04 completed: continuous Cantor expectation]
  Choice --> Approx[APP-03: general approximation]
  Limits[ARCH-03: limits and function class] --> MCT[GEN-03 completed: spatial monotone convergence]
  Limits -.-> Extended[EXT-01: extended reals]
  Approx -.-> MCT
  Lower --> MCT
  Lower --> Compatibility[APP-05 completed: Cantor compatibility]
  Expectation --> Compatibility
  MCT --> General[GEN-04/05 completed: spatial integral laws]
  BridgeChoice[ARCH-02: measure/function pairing] --> Bridge[BRIDGE-01: sublocale integration]
  Simple --> Bridge
  Finite -.-> L1[L1-01: completion]
  Concrete -.-> Compare[COMP-01: classical comparison]
```
