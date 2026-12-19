# From finite tables to a continuous game

A table tells us what to pay after finitely many yes-or-no tests. Imagine
replacing a complicated payoff by better and better tables. The average
size of the error goes to zero. What kind of thing is the limit?

On random coin streams it has three equivalent descriptions.

- A limit of tables, where two tables have distance equal to the expected
  absolute difference of their payouts.
- Two running accounts P and N, each accepting evidence that its total
  has exceeded a rational threshold. The net value is written [P − N].
- The conditional average of a continuous game played with one more
  independent random coin stream. Games are identified when they give
  the same net integral on every open region of the first stream.

All three descriptions work without evaluating a stream. The third
gives an operational way to realize a limit even when the limit itself
has [no continuous representative](LOWER_REALS.md#can-we-bound-the-average).

## Play one row

Suppose Ada starts with HTH. The rows of a table give her one coin for
an initial head, take half a coin for tails on the second toss and pay
a quarter for heads on the third. Her total is 3/4.

| Ben's first head | Chance | Row selected | Net payment for HTH |
| --- | ---: | --- | ---: |
| Toss 1 | 1/2 | Double the first row | +2 |
| Toss 2 | 1/4 | Quadruple the second | −2 |
| Toss 3 | 1/8 | Multiply the third by eight | +2 |
| Later | 1/8 | No row | 0 |

The average is still 3/4. The same trick works for infinitely many rows.
Ben selects row m with probability 2⁻ᵐ. Multiplying its payment by 2ᵐ
cancels the selection probability. The first-head events cover Ben's
random quotient, so each play is settled locally. There is no uniform
bound on how late a selected row can be.

The hard part is getting the right kind of rows. We need an absolutely
integrable game, so we cannot rely on the cancellation of two infinite
expected payments.

## The pointfree construction

In Lean a **clopen** is a test with an open complement. Both answers
are observable. We call a σ-frame clopen-generated here if every open
is a countable join of clopens. This allows a different sequence of
clopens for each open. It does not require one countable global basis.

### Write a lower function as a series

Take a nonnegative lower function f. For each rational r, cover {f > r}
by clopens. A request consists of one such clopen C and a lower target
q < r. Schedule the countably many requests so each recurs infinitely
often. Start with a running table S = 0.

Whenever this request comes up, pay r − q on the clopen region

    C ∩ complement({S > q}).

This is safe. On that region the current total is at most q and f exceeds
r. Outside it the total stays put. Every cut of a finite table is clopen,
so the next test is available. After enough visits, S exceeds q on C.

These are order statements between opens. The proof uses joins and
complements throughout. Taking the join over the cover and then over
all r > q recovers the exact cut {f > q} by roundedness. Thus **f is a
series of nonnegative rational clopen steps**, including where f may
be infinite. See [ClopenSeries.exists_series](../LocaleLean/Integration/ClopenSeries.lean).

### Measure distance before taking limits

The cost of an integrable pair is ∫P + ∫N. Define

    ‖s‖₁ = inf { ∫P + ∫N  |  [P − N] = s }.

Absolute value of the signed integral on any open is bounded by every
presentation cost. Consequently norm zero forces equality to zero on
all opens, which is exactly the equivalence relation defining the class.

When the positive and negative accounts have disjoint open supports,
their cost is optimal. Test on the positive support. Any competing pair
must collect at least the full positive amount there. The negative support
gives the other bound. This applies to the positive and negative parts
of any continuous integrable real function. In particular, two rational
clopen tables give the same class exactly at zero integral distance.

### Why this space is complete

Given a series of classes with summable norms, choose a pair for term n
within 2⁻ⁿ of its infimum. The total cost is finite. Form one lower
function by adding all the receipts and another by adding all the losses.
Monotone convergence proves both are integrable. The tail cost tends to
zero and bounds the norm of the remaining difference. This proves
completeness by the absolutely summable series criterion.

This part requires **no basis hypothesis**. Multiplication by constants
gives real scalars. Integration over each open and partial integration
are linear contractions. See [L1Norm](../LocaleLean/Integration/L1Norm.lean),
[L1Complete](../LocaleLean/Integration/L1Complete.lean) and
[L1Space](../LocaleLean/Integration/L1Space.lean).

On a clopen-generated base, apply the series construction to both accounts.
Their finite partial differences are integrable rational tables, and their
tail costs tend to zero. Hence the tables are dense. Lean constructs an
[isometric equivalence from their separated metric completion](../LocaleLean/Integration/L1Representation.lean)
that agrees with the original embedding. Continuous observations on this
space are uniquely determined by their values on tables.

### Recover the norm from one open at a time

Write s(U) for the signed integral on U. On a clopen-generated base,

    ‖s‖₁ = sup { 2s(U) − s(⊤)  |  U open }.

Think of flipping the sign outside U. Every such test gives a lower
bound on the norm. For a table the open where it is positive achieves
the bound. Approximating a general class by tables gives the supremum.
This [formula](../LocaleLean/Integration/L1Tests.lean) needs no choice of
a positive or negative region for the limiting class itself.

### The price of a continuous game

Apply the ticket construction separately to P and N and subtract the
two continuous games using the same ticket draw. The net expected
absolute payment is at most the chosen presentation cost. Restricting
the outer valuation to each open proves that the game realizes s.
Conversely, partial integration is a contraction, so every implementation
costs at least ‖s‖₁.

For any real r this gives an exact equivalence

    ‖s‖₁ < r   ⇔   some continuous game averaging to s has ∫|G| < r.

It follows that partial integration maps open balls onto open balls.
The [no-alarm prize](SIGNED_GAMES.md) shows why strictness matters.
Its value on opens is monotone, so the open-test formula gives norm equal
to price. Every continuous implementation has strictly positive expected
loss. Its absolute cost is therefore strictly higher than its price.
[Lean checks the sharp budget](../LocaleLean/Integration/L1Cantor.lean).

### What survives passage to Ran?

A continuous real function on Ran may have no continuous lift. A lower
function always lifts along a surjective frame map. Choose a lift U(q)
of each rational upper test independently. Take the supremum of the steps
paying q on U(q). The image of this supremum recovers every original
cut by roundedness. The chosen opens need no nesting condition.

Lift both accounts in this way. For a finite valuation on a fitted
σ-frame, the map to Ran preserves the integrals of the two accounts
and is injective on signed classes. Every presentation downstairs lifts
with the same cost. This proves a [surjective linear isometry](../LocaleLean/Integration/L1Random.lean)
between the two L¹ spaces, with no clopen hypothesis.

## Scope

| Result | Hypotheses |
| --- | --- |
| Real Banach space of signed classes | Any σ-frame and σ-valuation |
| Norm of a continuous integrable function equals ∫ of its absolute value | Any σ-frame and σ-valuation |
| Completion of rational clopen tables and open-test formula | Every open is a countable join of clopens |
| Converse Fubini | Same basis condition and an auxiliary factor with disjoint covering opens of masses 2⁻ᵐ for m ≥ 1 |
| Exact lower-function equality for integrable nonnegative inputs | Additionally a finite faithful base valuation |
| Isometry onto the random quotient | Finite valuation on a fitted σ-frame |

The general proofs are classical and pointfree. They use choice, including
to select clopen covers and near-optimal presentations. They do not
evaluate points, invoke a spatial representation theorem or identify
classes with pointwise functions outside a null set. The coin application
uses the previously established fair-coin model and its quotient facts.
A comparison with mathlib's spatial L¹ is separate from this intrinsic
completion theorem.

See [the Lean API](INTEGRATION_API.md#pointfree-l1-and-converse-fubini)
and page 15 of the [illustrated guide](../output/pdf/LocaleLean.pdf).
