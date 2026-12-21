# How many rounds of observation are there?

Suppose we give a display two lights for a yes-or-no question. One lights
up for yes, the other for no. In a space of open tests either answer must
now be open. What happens if we build new questions out of these lights,
then ask for lights for the new questions too?

**One full round suffices.** If we choose which lights to install, we
can keep adding genuinely new tests forever. Lean proves both statements
on the same random coin space.

| Request | What happens |
|---|---|
| Ask for all open-event indicators at once | Every new open has a complement. The second round is invertible. |
| Ask for every conditional probability in an experiment | The same conclusion holds. Even prices of new signed L¹ payoffs require no further refinement. |
| Choose individual alarms on disjoint regions | Each previously unrequested alarm still needs a new test. There are incomparable choices as well as infinite chains. |

Here *deciding* an open means giving it an open complement. In the
[no-alarm game](CONTINUOUS_CONDITIONING.md), the complement certifies
quiet forever in the refined logic. This gives no finite waiting rule
for someone who only sees the original tosses.

## Why countable unions were the obstacle

A σ-frame allows finite intersections and countable unions. If each
$V_n$ has a complement, expressing “none of the $V_n$” appears to
require a countable intersection. A σ-frame need not supply that
operation. The probability law gives us a way around this.

Write $b$ for the map taking an old report to its new test and $m$
for the new finite law. Assume every $bU$ has an open complement and
$m$ is faithful, so comparable tests of equal mass coincide. In the
conditioning construction, for every new open $A$ and every $ε>0$
there is an old report $U$ with

$$
A ∨ bU = ⊤, \qquad m(A ∧ bU)<ε.
$$

This is the [small-overlap theorem](../LocaleLean/Integration/ConditioningCalibration.lean).
It always covers the outside of $A$. The proof below turns it around.

### 1. Build the new test from the inside

Choose such a report $U_n$ for error $1/(n+1)$. Its complement
$V_n=¬bU_n$ lies entirely inside $A$. The part of $A$ it misses is
covered by $A∧bU_n$, of arbitrarily small mass. Thus

$$
A = \bigvee_n V_n = \bigvee_n ¬bU_n.
$$

Indeed, the join lies below $A$ and has the same mass. Faithfulness
makes the equality exact. No complement of $A$ was used. This is an
analogue of an Fσ representation, a countable union of closed pieces.

### 2. Cover the new test from the outside

Apply the small-overlap theorem to **each old image** $bU_n$. This
covers $V_n$ by an old report. Spend a summable sequence of error
budgets with sum below $ε$. Taking the union gives a single old report
$W$ and an error open $H$ with

$$
A ≤ bW ≤ A ∨ H, \qquad m(H)<ε.
$$

The containment on the left is exact. This is what lets us obtain
a disjoint open in the next step.

### 3. Make a complement with no overlap

Repeat step 2 with errors tending to zero and take $B=∨_k ¬bW_k$.
Every piece misses $A$ entirely, so $A∧B=⊥$. The union $A∨B$ covers
everything except for arbitrarily small error, hence has full mass.
Faithfulness gives $A∨B=⊤$.

[ConditioningNormalForm.lean](../LocaleLean/Integration/ConditioningNormalForm.lean)
proves these three steps as `CoversOutside.normal_form`,
`CoversOutside.outer` and `CoversOutside.boolean`. The argument uses
only the small-overlap property, old complements, finiteness and
faithfulness of the new law. No basis, filtration or sample points enter.

## The exact stabilization result

Start with a finite valuation on a fitted σ-locale. Fittedness means
that open neighbourhoods determine sublocales. Let $F(X)$ be the
refinement asking for the signed indicators of **all** original opens.
The arrows below act on tests.

```text
 X ────── step ─────▶ F(X) ────── step ─────▶ F(F(X))
                        ▲                        │
                        └── measured inverse ────┘
```

The first step gives a faithful Boolean σ-frame. It fills the entire
measured hull from the [conditioning construction](CONTINUOUS_CONDITIONING.md).
The second step has an inverse σ-frame map preserving the law. The
canonical map itself is an isomorphism, so the identification respects
all the tests already present.

The first step is invertible **exactly when** the starting law is faithful
and the starting σ-frame is Boolean. Without faithfulness it can identify
old tests of equal measure on their intersection. On random Cantor space
the law is faithful already. The first step is strictly enlarging there
because the original alarm has no open complement.

[ConditioningIteration.lean](../LocaleLean/Integration/ConditioningIteration.lean)
proves `step_bijective_iff`, `idempotent` and `second_inverse`.
The stronger `stable_after_deciding` allows any second family of signed
prices on the refined space. The [full conditional law](../LocaleLean/Integration/ConditionalLaw.lean)
decides the old reports, since each is itself an event in the experiment.
Thus `Experiment.stable` applies directly, without finding a new filtration.

## A hierarchy inside the first round

Divide the coin game into cells $D_n$ according to when the first head
appears. In cell $n$ there have been $n$ tails first. Ring alarm $E_n$
when the [rare-block average](../LocaleLean/Integration/UnboundedSections.lean)
exceeds $2^{n+2}$ in that cell.

* The cell has mass $2^{-(n+1)}$. The average has integral one, so the
  alarm costs at most $2^{-(n+2)}$, half the cell mass.
* Every nonempty open part of that cell still allows its alarm.
  A sufficiently late rare block can make the average exceed any fixed
  threshold.
* All other alarms are identically zero on that cell. After requesting
  any selection of those other displays, **every** new test restricted
  to the cell still agrees there with an old test.

The last assertion is an induction on the tests we can build. If an open
complement for $E_n$ had appeared, its restriction to $D_n$ would supply
an old open disjoint from a dense alarm. That open must be empty, which
would make the alarm fill the whole cell, contradicting its mass bound.

Let $T(S)$ be the collection of tests in the common measured hull after
requesting the alarms indexed by $S⊆ℕ$. Then

$$
E_n\text{ is decidable in }T(S) \iff n∈S,
\qquad T(S)⊆T(R) \iff S⊆R.
$$

For example, asking for alarms 0 and 2 leaves alarm 1 undecided. The
refinements for the even and odd alarms are incomparable. Asking for
alarms in order gives a strictly increasing chain.

```text
 T(∅)  ⊊  T({0})  ⊊  T({0,1})  ⊊  T({0,1,2})  ⊊  …
```

[SelectiveConditioning.lean](../LocaleLean/Integration/SelectiveConditioning.lean)
proves the restriction argument and `insert_iso`. Adding one indicator
to the requested family gives the same measured space over the previous
tests as running the single-event refinement there. This makes the chain
a sequence of genuine single-event steps.
[AlarmHierarchy.lean](../LocaleLean/Integration/AlarmHierarchy.lean)
proves `tests_order`, `fresh_complement`, `strict_chain` and `full_once`.

The general proofs are pointfree and use classical choice. The concrete
example imports the existing fair-coin construction, including ordinary
streams in the proof of density before passage to the random quotient.
The logical separation on the quotient uses opens and mass. No random
stream is picked.

The distinction is between how many **requests** we make and how many
**full rounds** are needed. The partial order above occurs within one
measured hull. The [measure algebra comparison](MEASURE_ALGEBRA.md)
identifies that hull, via the full refinement, with the usual fair-coin
event algebra. The hierarchy becomes an order of interior operators on
that single algebra. [Conditioning in stages](CONDITIONING_STAGES.md)
proves the general composition law for conditional laws along different
maps and identifies arbitrary two-stage price requests with a single
family. See [research directions](RESEARCH_DIRECTIONS.md) and the
[Lean examples](INTEGRATION_API.md#iteration).
