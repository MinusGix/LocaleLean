# Would you sell for 99 cents?

Ada gets a coin if the [alarm](SIGNED_GAMES.md) never rings. She can
ask for a fresh price after each toss. At every sufficiently late round
there is a report worth more than 99 cents. After **any** such report a
longer one can still take the price to zero.

So what does it mean to say the price settles? Lean proves three things
about this very same game.

* The average absolute pricing error tends to zero.
* Choose a probability budget, however small. One open event within
  that budget accounts for all the exceptions. For each accuracy we can
  name a round after which every price stays within that accuracy of the
  quote at that round, on every later report outside the event.
* There is no round after which **all** prices are safe from a swing of
  half a coin. The limiting prize has no continuous real-valued
  representative on the whole random quotient.

[NoAlarmMartingale.lean](../LocaleLean/Integration/NoAlarmMartingale.lean)
proves these as `recovers_prize`, `almost_uniform`, `late_swing` and
`no_representative`. The last result uses the earlier loss theorem.
A continuous representative splits into disjoint gains and losses, so
its absolute cost would attain the L¹ norm. For this prize the norm
equals the net price. Attaining it would require zero expected losses,
which every presentation of the prize fails to achieve.

[Continuous conditioning](CONTINUOUS_CONDITIONING.md) follows the
prize to a refined space where quiet forever becomes an open. Its value
on every old report is unchanged. The finite-prefix obstruction above
still applies to an observer who has only the original reports.

## What gets averaged?

A report is a finite word of heads and tails. Write C for the event
it describes, μ for fair-coin probability and A for the alarm. A word
of length n has weight 2⁻ⁿ. The quote is

    price(C) = prize.integralOn(C) / μ(C)
             = 1 − μ(A ∩ C) / μ(C).

The two extensions of C have equal weight and split its value between
them. This proves the averaging rule `price_children`. Every C meets the
alarm in positive mass. That explains why even the best quote falls
strictly short of one. The intersection contains a smaller cylinder
certifying the alarm, where the price is zero.

Why must there be high quotes? Look at how much the price table pays
on the alarm event. On a cell with price q this contribution is
q times the alarm mass, or equivalently (1 − q) times the prize value
on the cell. The total tends to zero by L¹ convergence. If every price
were at most 99 cents, the total would be at least one percent of the
prize value, which is at least half a coin. This proves
`eventually_near_one` for any positive tolerance.

## Where did the sample paths go?

An ordinary pathwise argument could fix an infinite sequence and follow
its quotes. The random quotient has no points. It does have all the
finite reports, their intersections, and countable unions of reports.
The proofs use exactly those operations. “Outside U” means we retain
each report C for which C ≤ U fails. Even a report that straddles the
boundary has to satisfy the bound. We never need an open complement of U.

The abstract results work on a σ-frame with a finite valuation. Each
[observation](../LocaleLean/Integration/Observation.lean) is a finite
partition of the top into positive-mass opens. Later partitions refine
earlier ones. The [conditional expectation](../LocaleLean/Integration/ConditionalExpectation.lean)
puts the average on each cell. It is a contractive linear projection.
Averaging coarse then fine, or fine then coarse, gives the coarse result.
A martingale is a sequence for which averaging any later table back onto
an earlier partition recovers the earlier table.

The [coin presentation](../LocaleLean/Integration/NoAlarm.lean) uses
ordinary streams to verify the cylinder basis before passing to the
quotient. The general probability proofs do not select a stream, lift
an L¹ class to a spatial representative, or appeal to a spatial
martingale theorem. They use classical Lean mathematics, including choice.

## How the convergence proof works

1. **Cap the quotes.** At cap K, score a proposed price a against a
   later quote x by 2ax − a². The best choice with |a| ≤ K is x clipped
   to [−K,K]. Refinement lets us reuse the previous bet at exactly the
   old expected score. Optimizing again improves the score by at least
   the weighted sum of the squared changes in the clipped prices.
   An L¹ bound B bounds the score by 2KB. The remaining possible gain
   tends to zero, so each clipped sequence is Cauchy in L¹.
2. **Remove the cap.** Uniform integrability means a single cap can make
   the L¹ clipping error small at every time. Completeness gives a limit,
   and conditioning it recovers every earlier quote. Conversely, every
   sequence of prices of one L¹ prize is uniformly integrable. Approximate
   its combined gains and losses from below by a finite staircase. Its
   height bounds the needed cap and its missing integral bounds the error
   simultaneously for every partition.
3. **Identify the limit.** The limit preserves the original integral on
   each event decided by some observation. Increasing finite unions extend
   this to all countable joins of such events. This gives the projection
   onto all the reports together. If these events generate every open,
   as finite words do here, equality of integrals identifies the prize.
4. **Control every later revision.** For a prize x let U be the union
   of all reports whose absolute quote exceeds t. Count only the first
   crossing. A new cell is already covered or disjoint from the previous
   union. Charge each new cell to the gains and losses in a presentation
   of x, then take the infimum of costs. This gives t μ(U) ≤ ‖x‖₁.
   Apply it to the difference between the limit and the round N price.
   The right side tends to zero. Use successively halved probability
   budgets for accuracies tending to zero and take one countable union.

See [the score proof](../LocaleLean/Integration/Martingale.lean),
[the upward theorem](../LocaleLean/Integration/LevyUpward.lean) and
[the maximal inequality](../LocaleLean/Integration/Maximal.lean).
Uniform integrability gives convergence in L¹. How much survives with
just a common bound on the L¹ norms?

## Almost sure convergence from the clippings

**The price still settles almost surely. Its limit is integrable.**
The proof stays inside the σ-frame, even if the observations do not
generate all its opens. There are two distinct problems. We have to find
the limit and then rule out large swings at arbitrarily late rounds.

### Find the limit by raising the cap

Write Sₙ for the round n table and Cₙ(K) for that table clipped to
[−K,K]. By the score argument each fixed cap gives a limit C(K) in
L¹. When we raise the cap, each entry moves away from zero without
changing sign. For 0 ≤ K ≤ L this gives the exact identity

    ‖Cₙ(L) − Cₙ(K)‖₁ = ‖Cₙ(L)‖₁ − ‖Cₙ(K)‖₁.

It survives the time limit. The numbers ‖C(K)‖₁ increase and are bounded
by the same B that bounds ‖Sₙ‖₁. Hence C(K) is Cauchy as the integer
caps rise. Its limit X has norm at most B. All the tables are fixed
by the final conditional expectation, so X is too.

### Control the whole future

Clipped tables need not be martingales. Applying a martingale maximal
inequality to them directly would leave a gap. Instead choose a high
cap K and a late round n. Write A = Cₙ(K). Then A is close to X in L¹.
The error ‖Sₙ − A‖₁ can be large, but for every m ≥ n its **increase**
satisfies

    ‖Sₘ − A‖₁ − ‖Sₙ − A‖₁
      ≤ ‖Sₘ‖₁ − ‖Sₙ‖₁ + 2 ‖Cₘ(K) − Cₙ(K)‖₁.

The first difference is
small because the norms increase to a finite limit. The second is small
by convergence at fixed cap.

Discard the round n cells where |Sₙ| exceeds K. They cost at most B/K
in mass. For a finite horizon m let Z be Sₘ − A on the retained cells
and zero elsewhere. On the retained cells the round n average of Z is
zero by fairness. On the discarded cells the round n average of the
removed part is Sₙ − A. Consequently

    ‖Z‖₁ ≤ ‖Sₘ − A‖₁ − ‖Sₙ − A‖₁.

Every revision from A on a retained cell through time m is a conditional
price of Z. Apply the maximal inequality to Z and to A − X. Together
with the discarded cells these cover all large deviations from the
prices of X. The bound is independent of m, so continuity of the
valuation passes it to the whole future. Splitting the mass budget
geometrically gives one exceptional open for every accuracy.

### What exactly converges?

For every δ > 0 there is an open U of mass below δ. For every ε > 0
there is a round N such that for all m ≥ n ≥ N and every round m cell
D with D ≰ U,

    |average of Sₙ on D − average of X on D| < ε.

The first average is the earlier quote on the ancestor of D. Testing
the limit on arbitrarily fine reports makes sense even when X has no
continuous representative. The limit is unique among classes fixed by
the final projection. Uniform integrability is exactly the additional
condition for convergence in L¹ to this X.

There is also a statement independent of X. For each k, form the open
union of all reports witnessing a swing larger than 1/(k+1) after N.
Meet the corresponding open sublocales over N, then join over k.
The entire resulting divergence sublocale has outer measure zero.
The single open U above covers it for every positive budget δ.

Lean sources are [the two limits](../LocaleLean/Integration/ClippingLimit.lean),
[the finite horizon estimate and uniqueness](../LocaleLean/Integration/AlmostSure.lean)
and [the divergence sublocale](../LocaleLean/Integration/MartingaleDivergence.lean).

### What can disappear in the limit?

In [double or nothing](../LocaleLean/Integration/DoubleOrNothing.lean),
start with one coin and bet it all on tails every round. At time n the
all-tails report has mass 2⁻ⁿ and wealth 2ⁿ. Every other report has
wealth zero. The expectation and L¹ norm are always one. Every fixed
clipping tends to zero in L¹. The wealth itself converges almost surely
to zero, since outside the first N tails it stays zero from N on.
Successive wealth tables remain at least half a coin apart in L¹.

The no-alarm game prices a fixed integrable prize. Here the almost sure
limit is worth zero and the initial stake is one coin. Pricing the limit
cannot recover the earlier quotes.

## A test for signed densities

Given another finite valuation ν, put ν(C)/μ(C) on each cell.
Additivity makes these tables a martingale. For generating observations,
[ValuationDerivative](../LocaleLean/Integration/ValuationDerivative.lean)
proves that a signed L¹ class with integral ν(V) on every open V exists
**exactly when** the ratio tables are uniformly integrable. A uniform
bound on the observed ratios suffices. Uniqueness follows by testing
opens. For the no-alarm prize the ratios lie in [0,1] and the resulting
class has no nonnegative lower density. The choice of representation
matters even for a one-coin prize.

On a fitted base the [change of law theorem](CHANGE_OF_LAW.md) identifies
this test with preservation of all null sublocales. Existence and
uniqueness of the signed density then require no generating sequence.

## From almost sure limits to local deadlines

[One bounded display](ALMOST_SURE_LAWS.md#countably-many-martingales-on-one-cover)
gives a common increasing clopen cover for any countable family of
L¹-bounded martingales over a finite fitted base. On each patch the
original tables converge uniformly to continuous versions of their
limits. The reports, bounds and deadlines may vary between processes.

[The local Cauchy criterion](LOCAL_CONVERGENCE.md#the-local-cauchy-criterion)
uses only swings of the original prices. In the reversing-stake game
there is a continuous limit and a cover for each precision. No nonempty
original open gives uniform convergence.

The choice of reports matters. On random Cantor space every countable
family of prices leaves a zero-or-one event whose prefix quotes oscillate
on a dense null sublocale. [Adding its limiting bit](ALMOST_SURE_LAWS.md#revealing-the-limit-can-leave-dense-divergence)
still leaves the original quotes with dense divergence.

[Lean examples](INTEGRATION_API.md#conditional-expectation-and-martingales)
