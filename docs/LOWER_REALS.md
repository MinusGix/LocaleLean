# What changes if functions take lower-real values?

Pages 5–15 of the [illustrated guide](../output/pdf/LocaleLean.pdf) follow
a coin bet from its finite approximations to conditional probability and two
independent streams. The [L¹ construction](POINTFREE_L1.md) takes
the final step from signed integrals back to continuous games.
This note connects
the pictures to the definitions and theorems in Lean.

## What an open tells us

An open represents a test that can succeed on positive evidence. On Cantor
space, seeing a head on toss five certifies “there is a head”. Waiting through
five tails does not certify “there will never be a head”. The positive test
is open. Its complement, the singleton consisting of all tails, is not.

A pointfree real function in LocaleLean pulls open sets of the reals back to
opens of the domain. In [Continuous.lean](../LocaleLean/Reals/Continuous.lean)
we can ask both `F (upperRay q)` and `F (lowerRay q)`. They mean “above q”
and “below q”. The comparisons have to fit together. For instance, if p < q,
the two tests “above p” and “below q” must cover the domain.

For the indicator of an open U, being above 1/2 means U. Being below 1/2
would require its complement to be open. That explains the clopen hypothesis
in the current real-valued indicator API. On the random Cantor quotient the
odd and even first-head events become complements. Another way to proceed
on the original space is to ask only the above-threshold questions.

## The presentation

[LowerReals.lean](../LocaleLean/LowerReals.lean) presents a σ-frame with one
generator per rational. A map into it is equivalent to a `LowerFunction X`
by `LowerFunction.equivHom`. Its opens U(q) = `f.above q` obey three laws.

- U(q) = top for q < 0,
- U(r) ≤ U(q) whenever q < r,
- U(q) = ⋁ { U(r) | q < r }.

Only the first and last laws are relations. The middle law follows because
U(r) is one of the terms in the join at q. The last law says that a strict
lower bound can always be improved locally.
It is a countable join. No finite upper bound is required. The family that
is always top represents positive infinity. For ordinary nonnegative F use
U(q) = F(upperRay q). For the indicator of an arbitrary open A the family
is top below 0, A from 0 inclusive to 1 exclusive, and bottom from 1 onwards.

A countable supremum has tests U(q) = ⋁ₙ Uₙ(q). Interchanging two countable
joins proves the last law. In particular, increasing limits stay in this
class. This construction supplies no general negation or subtraction.

[Indicator.lean](../LocaleLean/LowerReals/Indicator.lean) implements
`step c A`, `indicator A`, `ofRat c`, zero and infinity. Negative step
heights are clipped to zero. [Continuous.lean](../LocaleLean/LowerReals/Continuous.lean)
proves that `NonnegFunction.toLower` preserves and reflects order.
[Spatial.lean](../LocaleLean/LowerReals/Spatial.lean) identifies lower functions
on the opens of an ordinary space with lower semicontinuous functions to
`ℝ≥0∞`. In familiar terms, the set where the value exceeds any given bound
must be open.

## Integrating the tests

Following [Vickers, Definition 9](https://sjvickers.github.io/integration.pdf#page=9),
use finite rational levels 0 = q₀ ≤ q₁ ≤ … ≤ qₖ. Take the supremum of

    Σᵢ (qᵢ − qᵢ₋₁) μ(U(qᵢ))

over all such lists. Each term measures a horizontal strip at its upper
edge. Repeated levels contribute zero. For an open indicator the lists with a single positive level tending
to 1 from below recover μ(A). The exact level 1 contributes zero because
the test is strict.

For f(x) = x on [0,1] with length measure, the test at q in [0,1] has
length 1 − q. With n equal strips the sum is (n − 1)/(2n), tending to 1/2.
Every clopen simple function on this connected space is
constant. The existing `lowerIntegral` can only see zero below f.

Lean checks both values and the strict inequality in
[UnitInterval.lean](../LocaleLean/Integration/UnitInterval.lean).

## Why increasing limits commute with integration

For an increasing sequence, crossing any particular threshold happens at
some finite stage. In Lean, `(supSeq f).above q` is the countable join of
the stage tests. The valuation is continuous on increasing joins. At a fixed
list of levels we can use a common stage for the finitely many strips. Taking
the supremum over stages and over lists in either order gives

    layerIntegral μ (supSeq f) = ⨆ n, layerIntegral μ (f n).

[Horizontal.lean](../LocaleLean/Integration/Horizontal.lean) proves the
finite-sum and refinement lemmas. [Layer.lean](../LocaleLean/Integration/Layer.lean)
proves `layerIntegral_supSeq` on every σ-frame. Only the integral identity
needs monotonicity. The least upper bound `LowerFunction.isLUB_supSeq` exists
for any sequence. Neither result requires points or finite total mass.

[LayerCantor.lean](../LocaleLean/Integration/LayerCantor.lean) applies this to
the first heads occurring at toss 1, 3, …, 2n − 1. Pulling the limiting
indicator back to the random locale gives its two-sided clopen indicator.
The expected payoffs increase to 2/3.

## How the constructions compare

- [LayerComparison.lean](../LocaleLean/Integration/LayerComparison.lean) proves
  agreement on nonnegative rational clopen simples. The old integral takes
  a supremum over those minorants, so it is bounded by the new one. Under a
  probability valuation and uniform simple approximation, slightly raising
  each approximant also gives an upper bound and the two integrals coincide.
- [LayerSpatial.lean](../LocaleLean/Integration/LayerSpatial.lean) proves equality
  with mathlib’s Lebesgue integral for every Borel measure. Finite lists of
  thresholds give measurable staircases. Two lists can be merged to improve
  both estimates. Their pointwise supremum recovers the value at every point,
  including infinity. The usual integral of each staircase is its strip sum.

## Adding payoffs without points

Suppose one test guarantees more than 2 coins and another guarantees more
than 3. Together they certify more than 5. We can also split 5 as 1½ + 3½,
or use any other rational split. Either test may use a negative bound, which
matters when one payoff is zero. [Add.lean](../LocaleLean/LowerReals/Add.lean)
collects all these ways of passing the test.

    (f + g).above q = ⋁ a : ℚ, f.above a ⊓ g.above (q − a)

This gives an ordered additive commutative monoid. Addition commutes with
pullback and countable suprema in each argument. For two increasing sequences
one common stage suffices by `supSeq_add_supSeq`.
[AddComparison.lean](../LocaleLean/LowerReals/AddComparison.lean) checks
compatibility with the original two-sided addition and with ordinary evaluation.

### Why the integral adds

Take a bonus of c ≥ 0 on an open U. At height q there are two ways to clear
the bar. The original payoff f may already exceed q, or the bonus may apply
and f may exceed q − c. Write F(q) for the first test. The combined open is

    F(q) ⊔ (U ⊓ F(q − c)).

The overlap is exactly U ⊓ F(q). The valuation law counts this overlap once
on each side. Inside U the graph rises by c, adding a rectangle of area
c μ(U). [Horizontal.area_shift](../LocaleLean/Integration/Horizontal.lean)
checks the area even at the strict upper edge by approaching c from below.
Writing I for the integral and Iᵤ for its restriction, we get

    I(f + c 1ᵤ) + Iᵤ(f) = I(f) + c μ(U) + Iᵤ(f).

If I(f) is finite, Iᵤ(f) is finite too and cancels. If I(f) is infinite,
monotonicity already gives I(f + c 1ᵤ) = ∞. This avoids subtracting infinities.

For a general second payoff g, list finitely many rational levels in increasing
order, starting at zero. Credit each increment on the open where g clears
its upper level. Adding more levels can only improve this staircase. Eventually
including every nonnegative rational recovers g by roundedness.
[Approximation.lean](../LocaleLean/LowerReals/Approximation.lean) packages the
argument as `LowerFunction.induction_on`. Prove a property at zero, preserve it
when adding a rational step and pass to increasing limits.

[LayerAdd.lean](../LocaleLean/Integration/LayerAdd.lean) uses this principle
to prove `layerIntegral_add` and the countable sum formula. It also proves
uniqueness. Any additive map preserving increasing limits and giving the same
values on rational open steps agrees with `layerIntegral` everywhere.

On page 9, the first-heads bet pays with probability 2/3 and a bonus for
an opening tail pays with probability 1/2. Their sum pays at least one coin
on every run and two coins with probability 1/6. Both calculations give 7/6.
See `CantorSpace.oddHeads_bonus_integral` and `oddHeads_inf_tailsBonus` in
[LayerCantor.lean](../LocaleLean/Integration/LayerCantor.lean).

The implementation keeps classical `ℝ≥0∞` outputs and uses classical choice.
Signed arithmetic still requires more information.

## Multiplication and change of density

Suppose we learn that the first toss was tails. Half of the original
probability remains possible. To make its total one again, give every
run starting with tails twice its former weight and give the others zero.
This is the density `2 * 𝟙ₒ tailsBonus.elt` on page 10. The odd-toss bet
and the opening tail occur together with probability 1/6. Doubling that
gives 1/3. Lean checks the normalization and the result on the original
space and transports the calculation to the random quotient in
[LayerCantor.lean](../LocaleLean/Integration/LayerCantor.lean).

The general rule lets us change the weights or multiply the payout.

    (∫ₗ f ∂(g •ₗ μ)) = ∫ₗ g * f ∂μ

[Mul.lean](../LocaleLean/LowerReals/Mul.lean) builds multiplication from
strict tests. For q ≥ 0, take the join of the opens
`f.above a ⊓ g.above b` over positive rationals a and b with q ≤ a b.
At q = 0 we still need two positive witnesses. A zero factor can never
supply one, even if the other factor is infinite. Negative thresholds
always pass. These rules give a commutative semiring, with multiplication
preserving countable suprema in each argument and commuting with pullback.

The key calculation in [LayerDensity.lean](../LocaleLean/Integration/LayerDensity.lean)
uses two rational payments. If one pays a on U and another pays b on V,
their product pays a b on U ⊓ V. The integral is a b μ(U ⊓ V).
The first use of open-step induction extends this to an arbitrary payoff
multiplied by one step. A second use extends it to arbitrary densities.
The same argument works inside any open, so successive density changes
compose by multiplication. No complement, point or finiteness assumption
enters this proof.

The [comparison theorems](../LocaleLean/Integration/LayerDensityComparison.lean)
recover the original simple density valuation and mathlib’s `withDensity`
on Borel measures. For syntax and import examples see the
[integration API](INTEGRATION_API.md#notation-and-change-of-density).

## Two independent coin streams

Ada wins if her first head comes on an odd toss. Ben wins if his first
toss is tails. They flip independently. Pay **one** coin if either wins,
even if both do. On page 11 of the illustrated guide each box has weight
1/6. We can count the wins in either direction.

- Start with Ada. She wins with probability 2/3. Otherwise Ben has a
  half chance of rescuing the bet. That gives 2/3 + (1/3)(1/2) = 5/6.
- Start with Ben. He wins with probability 1/2. Otherwise Ada has a
  2/3 chance. That gives 1/2 + (1/2)(2/3) = 5/6.

[TonelliCantor.lean](../LocaleLean/Integration/TonelliCantor.lean)
proves the result on the product of two random Cantor quotients. A point
of the product would project to a point of the first quotient. There are
none. The boxes represent shares of probability, and we can add up those
shares without picking a single outcome.

### What replaces fixing a point?

Ordinarily we fix Ada’s outcome and measure the set of Ben’s outcomes
that would win. We can instead ask which observations about Ada suffice
to guarantee that this chance exceeds, say, 3/4. Seeing Ada win is
enough. To guarantee a chance above 1/4 we need no information about
Ada at all, since Ben alone gives us 1/2.

For an open event W on the product and a nonnegative rational q,
[sectionMass](../LocaleLean/Integration/SectionMass.lean) asks for rectangles

    A × B ≤ W      with      ν(B) > q.

Every such A certifies the test. The open where the test succeeds is
the least upper bound of all these A’s. For a genuine point x,
[innerIntegral_above_iff](../LocaleLean/Integration/TonelliPoint.lean)
recovers the usual calculation with x fixed, even for a general payoff.

Why does that upper bound exist if we can only take countable joins?
Every product open has a countable rectangle cover. Take finite lists
from the cover. Intersect their A’s and join their B’s. On the common
base we can count all those ways to win, with overlaps counted only
once. There are countably many finite lists. The
[rectangle cover argument](../LocaleLean/SigmaFrame/TensorCover.lean)
shows that these lists suffice for the test, independently of the cover.

### From rectangles to Tonelli

Integrating the section mass against μ defines the product valuation.
On A × B this gives μ(A)ν(B). Those values determine every finite union
by inclusion–exclusion. If an overlap already has infinite mass, the union
has infinite mass too. Otherwise we can cancel the overlap safely.
Increasing limits then determine every open. Exchanging the factors
preserves rectangle masses, so it preserves the whole valuation.

For a payoff f, take the section mass of each open “f exceeds q”. Use
these lower functions as the widths of the horizontal strips from page 7.
Adding the strips and passing to the limit gives a new lower function on
Ada’s side, the inner integral. Integrating each finite sum gives exactly
the corresponding sum for the product valuation. Monotone convergence
finishes the proof. [Tonelli](../LocaleLean/Integration/Tonelli.lean)
therefore works for every nonnegative extended lower function on this
σ-frame tensor, with arbitrary σ-valuations. This domain restriction
matters. The theorem makes no assertion about arbitrary measurable
functions on a completed product σ-algebra or signed payoffs.

## The exceptional coin stream

Page 12 of the [guide](../output/pdf/LocaleLean.pdf) reuses Ada and Ben’s
independent coins. The stakes double every toss. Suppose Ben’s first head
comes on toss m. If Ada has had only tails so far, win 2ᵐ coins for odd m
and lose 2ᵐ for even m. Otherwise pay nothing. If Ben never gets a head,
there is no payment.

Every play has a finite payoff. For a given m, Ben’s required pattern
has probability 2⁻ᵐ and so does Ada’s. The expected magnitude from that
toss is therefore 2ᵐ × 2⁻ᵐ × 2⁻ᵐ = 2⁻ᵐ. These magnitudes sum to 1.
Odd tosses contribute 2/3 in winnings and even tosses cost 1/3.
The signed expectation is **1/3**.

Now fix Ada at all tails. Only Ben’s pattern is left to check. Each
possible toss contributes a full coin in expectation, positive or negative.
Both totals diverge. Assigning a value to infinity minus infinity here
would change the meaning of the inner integral.

The [Lean example](../LocaleLean/Integration/FubiniCantor.lean) uses a
pair of lower functions, one for winnings and one for losses. It checks
finite payoffs, the two infinite section integrals, and both orders of
integration. Once we know Ada’s first head, only finitely many payments
can still be possible. On the random quotient the tests “Ada’s first head
is on toss m” cover everything. This proves the exceptional sublocale
itself becomes empty in this game.

### What works in general?

For an absolutely integrable pointfree real function F, first average
|F| over the second factor. Call this lower function S. By Tonelli its
integral is finite. The test S > n has mass at most the integral divided
by n for every positive integer n. The sublocale where all these tests
hold therefore has outer measure zero. This argument works without
points. Where a point exists, passing all the tests means exactly that
the corresponding section fails absolute integrability.

The signed inner integral keeps separate accounts for the positive
and negative parts. Each account has finite total integral. We can
subtract those finite totals on any open region and get a real number.
Two pairs represent the same signed class when these answers agree on
all opens. To check that averaging over Ben respects this rule, test the
answer on any open A for Ada. Tonelli gives the original integral on
the cylinder A × top. Agreement on product opens therefore suffices.

### Where the random quotient helps

For a finite valuation on a fitted σ-frame, equality of the signed
classes represented by (P, N) and (Q, M) has a concrete test on Ran.

    P + M = Q + N

All four terms here are pulled back to the quotient. There is no
subtraction of infinite values. To see why the test is exact, suppose
two integrable lower functions have identical integrals on every open.
Compare the region A where the first exceeds r with its part C where
the second also exceeds q, for q < r. Restricting from A to C loses at
least r per unit of lost mass for the first function, and at most q for
the second. The losses agree, so A and C have equal mass. The faithful
valuation on Ran identifies these nested opens. Varying the thresholds
recovers equality of the lower functions.

On Ran the closed sublocales S ≤ n also have join top. Equality on all
these bounded pieces detects equality globally. In general this says
less than an open cover, and we do not infer that every outer-null
sublocale disappears. The coin game has the stronger open cover above.

## Can we bound the average?

A closed patch says “the average never exceeds n here.” An open patch
lets us **recognize** such a bound from an observation. That extra
information matters even after passing to the random quotient.

In [the first game](../LocaleLean/Integration/FirstHeadRepresentative.lean),
each tail before Ada’s first head adds one term to her average over Ben.
The terms alternate +1, −1, +1, … . They cancel in pairs. Her average
is one if her first head lands on an even toss and zero if it lands on
an odd toss. Both answers have open tests, and on Ran those tests cover.
This gives a continuous representative of the signed inner integral.
Its expectation is 1/4 + 1/16 + … = 1/3. Lean proves the balance by
adding the losses to both sides, so the calculation never needs ∞ − ∞.

### A continuous game with no local bound

Change the rules. Ben plays on the random quotient, where some first
head is guaranteed by the cover. If it comes on toss m, inspect Ada’s
tosses m through 3m − 1. Pay 4ᵐ if all 2m are tails and zero otherwise.
Once Ben’s first head and that finite block are known, the payment is
settled. This defines a continuous real payoff.

For m = 4, eight tails earn 256 coins. Fix Ada’s stream with those
eight tails. Ben has a 1/16 chance of selecting that block, so it adds
16 coins to her average. Before we see Ada’s stream the block has
probability 1/256, bringing its expected contribution down to 1/16.
In general the contribution is 4ᵐ × 2⁻ᵐ × 2⁻²ᵐ = 2⁻ᵐ. The total is one.

Now try to certify a bound from any finite observation of Ada’s stream.
Pick m beyond the observed tosses with 2ᵐ larger than the proposed bound.
The required block of tails still has positive probability, and it alone
adds 2ᵐ to her average over Ben. Every nonempty open on Ada’s random
quotient therefore meets the region above the bound. The bounded closed
patches still have join top, yet **no nonempty open carries a bound**.
[Lean rules out even a continuous representative of the signed class](../LocaleLean/Integration/UnboundedSections.lean).

### What supplies an open cover?

Write A(q) for the open test f > q. On a finite fitted base, the exact
test for a bounded open cover on Ran is a sequence of opens U(n) on the
original base. Their union must have full mass and each intersection
U(n) ∩ A(n) must have zero mass. Passing to Ran turns those conditions
into a cover and disjointness.

There is a second issue. A lower function gives us “above” tests.
A continuous real function also needs “below” tests. Even the indicator
of A(2) in the new game fails here. It is bounded by one. Its winning
region meets every nonempty open, yet has mass at most 1/2 by Markov’s
inequality. There is no open test that can certify a loss and cover the
rest of the space.

For an integrable nonnegative lower function the following single test
is necessary and sufficient for continuity on Ran. For every pair of
rationals p < q, find an open V such that

- V ∩ A(q) has mass zero, and
- V ∪ A(p) has full mass.

Think of V as a certificate for an upper bound q, with a little slack
between p and q. On Ran, take p = n − 1 and q = n. The mass missed
by the union of the certificates is bounded by every tail mass, hence
zero by integrability. Faithfulness makes the union top. This is the
open cover. Taking the union of certificates with p < q < r gives the
missing test f < r. [The construction](../LocaleLean/LowerReals/Realization.lean)
uses only countable joins and the relations for the real line.

For a signed class on Ran the test must hold for both parts of **some**
integrable presentation. Cancellation can improve the presentation.
When a continuous representative exists it is unique, and its integral
agrees with the class integral. See the
[Lean API](INTEGRATION_API.md#continuous-representatives).

What if we pay one coin whenever the average stays **at most** two?
[The no-alarm game](SIGNED_GAMES.md) turns that closed event into a
test of what signed random variables can express.
