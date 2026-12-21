# Can a new open tell us anything new?

Imagine an alarm that can ring after any number of tosses. To certify
**alarm**, wait until it rings. To certify **quiet forever**, how long
would you wait?

In the [coin game](MARTINGALES.md), every nonempty open report still
allows the alarm. Yet quiet forever is worth at least half a coin.
Passing to the random quotient leaves this tension intact. There is no
open complement for the alarm, even after all the almost sure laws hold.

Now ask for a continuous display of the final alarm probability. Give the
display the entire stream of reports. Its price for the alarm should be
the indicator of the alarm. A continuous real display lets you ask both
“above half?” and “below half?”. That second test is precisely the
missing open.

**Lean proves that adjoining this test is necessary and sufficient.** In
the resulting space, quiet is a genuinely new open. On every old report
its mass is exactly the expected payout of the old no-alarm prize.
No finite waiting rule has appeared. We changed which tests count as open.

- [The single-event theorem](../LocaleLean/Integration/ConditioningEvent.lean)
  proves `event_iff` and `factors_iff_complement`.
- [The coin application](../LocaleLean/Integration/NoAlarmConditioning.lean)
  proves `alarmPrice_eq`, `quiet_complement`, `quiet_is_new` and `quiet_value`.
  The coin reports here generate all the old opens. This first example
  isolates continuity, since the final observation already reveals the event.

[Conditioning in stages](CONDITIONING_STAGES.md) gives a second
construction covering arbitrary measured maps out of a finite
fitted base. It removes the generating filtration hypothesis for
the kernel on the hull, proves its tower law and treats successive
requests on the modified report spaces. The finite-observation
construction below also supplies the approximation by quotes.

## An observer who only sees part of the experiment

Let $Z$ be the opens of an experiment with law $τ$. Let $X$ be the opens
of its reports with law $μ$. A report $U$ names an event $hU$ in the
experiment. The inverse image $h$ preserves the open operations and
$τ(hU)=μ(U)$. We can ask for the probability of any open event $E$ in
the experiment, even one the reports never reveal.

A σ-frame is a collection of tests closed under finite intersections
and countable unions, with the usual distributive law. An open is a
positive test. Its negation need not be another open. A continuous real
function gives open tests for belonging to every rational interval.

The [conditional law](../LocaleLean/Integration/ConditionalLaw.lean)
constructs **one refined report space** $R$ carrying a law $m$, a copy
$bU$ of every report, and a continuous function $K_E$ for every $E$.
The experiment may have arbitrarily many events. They share the same space.

| What the display must do | Lean theorem in `Experiment` |
|---|---|
| Return 0 for impossibility and 1 for certainty | `prob_bot`, `prob_top` |
| Stay in [0,1] and respect inclusion | `bounds`, `mono` |
| Satisfy $K_E+K_G=K_{E∨G}+K_{E∧G}$ | `modular` |
| Recover joint mass by $∫_{bU} K_E\,dm=τ(E∧hU)$ | `calibrate` |
| For increasing $E_n$, give $\{K_{∨_n E_n}>q\}=∨_n\{K_{E_n}>q\}$ | `increasing_cut` |
| Make every old report decidable when all event prices are requested | `decides` |
| Give the same generating family for any generating sequence of reports with the same observation map | `density_eq` |

The increasing-union identity is an equality of opens. Different pieces
of the open on the left may need different stages on the right. No
uniform deadline is asserted. Modularity and this identity together give
the usual finite and increasing-union laws for probabilities, with the
latter expressed on strict lower cuts.

### What the hypotheses buy

The report law is finite and faithful. Faithful means that comparable opens
of equal mass coincide. The report σ-locale is fitted, so its sublocales
are determined by their open neighbourhoods. A sequence of increasingly
fine finite observations with positive cells generates its opens. This
last assumption supplies the densities. The experiment itself needs no
such sequence and no fittedness or faithfulness. Its total mass agrees
with the finite report mass.

The conditional prices start life as signed L¹ classes, determined by their
integrals over reports. For fixed $E$, use the valuation $U ↦ τ(E∧hU)$.
Its mass on every report cell is at most the cell mass. The
[finite ratio theorem](../LocaleLean/Integration/ValuationDerivative.lean)
therefore gives a unique density. Changing the filtration does not change
these integrals. The construction also works directly for any chosen family
of signed L¹ classes on a finite fitted base, without a generating filtration.
For example, one can ask only for the conditional expectations of selected
payoffs using `conditional_integralOn`.

## Why the new tests add no randomness

Suppose an observer sees only a blank report. A constant price of ½ and
the outcome of a fresh fair coin have identical averages on all the old
reports. The coin adds information. A minimality theorem based on those
averages alone needs to exclude this possibility.

Here is the key fact about the space we built. For **every** new open $A$
and every $ε>0$, there is an old report $U$ with

$$
A ∨ bU = ⊤, \qquad m(A ∧ bU) < ε.
$$

So an old report covers everything outside $A$, with arbitrarily little
overlap. The report may depend on the tolerance. This is
[`approximate_complement`](../LocaleLean/Integration/ConditioningCalibration.lean).

Let $a$ be any valuation bounded by $m$, for example the mass weighted by a
price between zero and one. Inclusion–exclusion gives

$$
a(A) = a(⊤) - a(bU) + a(A ∧ bU).
$$

The last term lies between zero and $ε$. Knowing $a$ on the old reports
determines $a(A)$ exactly. We call a refinement with this uniqueness
property **determining**. The proof uses the overlap estimate to obtain
that property. The definition only asks for uniqueness of dominated
valuations. The blank report with the extra coin fails it.

Two continuous probabilities calibrated to the same event now induce the
same valuation on every refined open. Faithfulness turns this into equality
of their rational cuts. This proves `Experiment.unique`. The distinction
between new open tests and new probabilistic information is the reason the
construction works.

## In what sense is it canonical?

Consider any other fitted, faithfully measured, determining refinement $Y$
of the same reports. Suppose it displays continuous [0,1]-valued prices
with the right averages on the old reports. **There is exactly one
measure-preserving σ-frame map from the generated report opens to the
opens of $Y$ extending the original tests.** It carries every price to
the corresponding price in $Y$. Faithfulness makes this map injective.
In the direction of locale maps the arrows reverse.

```text
                     unique comparison
 generated opens R ───────────────────────▶ opens of Y
                 ▲                            ▲
                  ╲                          ╱
                   ╲                        ╱
                        old reports X
```

This is [`Experiment.factors_of_calibrated` and `Experiment.map_prob`](../LocaleLean/Integration/ConditioningCalibration.lean).
The competing displays only need calibration and bounds. The theorem
does not assume the probability laws for those displays separately.
For signed classes the more general [`factors`](../LocaleLean/Integration/ContinuousConditioning.lean)
uses the stronger condition of representing the transported class on
every refined open.

## Which part depends on the hidden experiment?

Ask for just one event and the answer can depend very much on which event
you pick. Ask for **all** the open-event prices and the dependence
disappears from the shape of the report space.

* Every old report $U$ is itself an event $hU$ of the experiment. Its
  conditional probability is its indicator. The threshold below ½
  therefore supplies a complement for $U$.
* Conversely, once the images of the old opens have complements, the cuts
  of every old lower function have separators. In a finite faithful
  refinement this gives a continuous version of **every** old signed
  L¹ class, even an unbounded one.

So for a fitted, faithfully measured comparison space, the unique map
from the full refinement exists exactly when every old report has an
open complement there. This characterization mentions neither the
experiment nor a filtration. Lean proves it as
[`factors_iff_decides`](../LocaleLean/Integration/ConditionalLaw.lean).
The same file proves `realizes_all` and `reports_iso`. Two experiments
with the same measured report base give isomorphic full refinements over
that base, even when their hidden events differ. The numerical conditional
probabilities can differ. In [the two-coin experiment](JOINT_RANDOMNESS.md#two-ways-to-make-a-pair),
the observer sees the first stream. The conditional price of a second-stream
ticket is constant under independence and is the corresponding
first-stream indicator under copying. Both experiments give exactly
the same measured reports to the observer.

[One full round suffices](CONDITIONING_ITERATION.md). Deciding every
old open forces all the new opens to have complements as well. If we
choose individual event prices, we can get an infinite strict hierarchy
inside that single full refinement.

### Inside the proof

1. [Build an ambient σ-frame](../LocaleLean/Integration/ConditioningHull.lean)
   from the dual lattice of sublocales. Give the element corresponding to
   $D$ mass $μ(⊤)-μ^*(D)$ and identify elements equal in measure. An old
   open is represented by its closed complement in this reversed order.
   Its open sublocale supplies the opposite test. Approximating $D$ by
   an open neighbourhood gives exactly the small-overlap estimate above.
2. [Realize the prices](../LocaleLean/Integration/ContinuousVersion.lean).
   The old lower cuts now have complements. These separate any two
   rational thresholds. Integrability and faithfulness supply a bounded
   open cover. Realize each account and subtract the continuous reals.
3. [Keep just the generated opens](../LocaleLean/Integration/ContinuousConditioning.lean).
   Close the old reports and requested real tests under σ-frame operations.
   The [fittedness proof](../LocaleLean/Integration/ConditioningFitted.lean)
   uses interpolation of rational intervals. Comparison uses preservation
   of outer mass on sublocales and uniqueness of continuous versions.
4. [Recover order](../LocaleLean/Integration/ConditioningOrder.lean).
   What forces a price to be nonnegative is monotonicity of its integral
   as the report grows. Compare integral **increments** on nested reports.
   For increasing events the supremum of lower cuts is bounded above by
   the limiting price and has the same total integral. Faithfulness forces
   equality.

## Where this sits

[Simpson's measure and randomness construction](https://www.sciencedirect.com/science/article/pii/S0168007211001874)
gives a smallest full-mass sublocale. The alarm shows the further question
that survives that passage. Which real-valued tests can we make continuous
while keeping the old reports determining?

Canonical disintegration also has a classical route.
[Jamneshan and Tao](https://arxiv.org/abs/2010.00681) construct functorial
compact Hausdorff models for probability algebras in considerably greater
generality with respect to countability. The question here fixes the
original σ-frame and can specify just one price. We can identify the
least extra tests that price forces. A comparison between the resulting
spaces remains open in this project.

The proofs use no sample points in the general construction. They do use
classical choice. We have a conditional law **on opens**, with continuous
real values and countable continuity on lower cuts. Extension to arbitrary
measurable events, a family of measures indexed by ordinary sample points,
and disintegration on individual fibres are separate questions.

See the [Lean examples](INTEGRATION_API.md#continuous-conditioning) and
[research directions](RESEARCH_DIRECTIONS.md).
