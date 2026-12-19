# A prize that needs losses

Give Ada one coin if an alarm **never** rings. The alarm watches her
stream in the [rare-block game](LOWER_REALS.md#a-continuous-game-with-no-local-bound).
It rings as soon as the evidence puts her average over Ben above two.

That average has expectation one. The alarm therefore rings with probability
at most one half. Every finite observation still leaves a positive chance
of triggering it. So the prize is worth at least half a coin, yet no finite
observation can guarantee even a fraction of it.

Can a game settle after finite observations if we only ask it to match
the prize **on average over Ben**, for every open test of Ada?

## The ticket trick

List the finite tests that trigger the alarm. Number them from one.
Give Ada one coin. Let Ben's first head select a test. If that is the
first test Ada passes in the list, charge her two raised to its number.
Otherwise charge nothing.

If the first success is test three, the charge is eight coins with
probability 1/8. Her net payoff is −7 with probability 1/8 and +1 with
probability 7/8. The average is zero. With no alarm she keeps the coin.

The important detail is **first**. Test m and all its predecessors involve
only finitely many observations. That makes each selection decidable
locally and prevents two tests from charging for the same alarm. Ben
lives on the random quotient, where the first-head alternatives cover.

To reduce losses, check the first N tests in advance. If any passes,
pay zero and stop. Otherwise run the ticket game on the remaining tests.
The expected loss is at most the probability of an alarm missed by the
first N tests. This tends to zero. No fixed N suffices.

## What Lean proves

[ClosedDensity](../LocaleLean/Integration/ClosedDensity.lean) works with
any finite valuation μ. If U is the alarm open, the value on an open V is

    ν(V) = μ(V) − μ(U ∩ V) = μ(U ∪ V) − μ(U).

This is itself a σ-valuation. It satisfies ν ≤ μ, and μ splits as ν plus
the restriction to U. For faithful μ, **ν has a nonnegative lower density
exactly when U has an open complement**. Indeed, a density f would satisfy
f + 𝟙ₒ U = 1 by faithfulness and equality of the integrals on every open.
The cuts at zero and one make {f > 0} the required complement.

[NoAlarm](../LocaleLean/Integration/NoAlarm.lean) specializes this to
random Cantor space. The alarm meets every nonempty open and has mass
at most 1/2. It has no open complement. Every integrable lower pair for
the prize has strictly positive expected losses. The same holds for
the actual negative part of any absolutely integrable continuous game
giving this conditional average, over any auxiliary σ-frame in the theorem.

[RandomTicket](../LocaleLean/Integration/RandomTicket.lean) proves that
**every open indicator** on random Cantor space is the inner integral of
a continuous nonnegative game on two copies of that space. The proof
checks the integral on every open, without evaluating either random stream.
It applies this construction to both accounts after cancelling a finite
union of alarm tests. Sampling both accounts is a variant of the upfront
coin strategy above. For every ε > 0 it produces a continuous game G with
the correct conditional average and

    0 < ∫ G⁻ < ε.

Here G⁻ = max(−G, 0) is the actual loss after netting. There is no
minimizer. Merely matching the overall expectation would be easy.
The constant equal to the price would do.

## What kind of number is the average?

A scalar is still an ordinary real. The issue is what information about
a varying quantity we may request. Three descriptions are useful.

| Object | What we can ask |
| --- | --- |
| Continuous real on Ran | Can we certify either strict inequality from open evidence? |
| Nonnegative lower function | Can we certify that the value exceeds a threshold? |
| Signed integrable class | What is the net integral on each open region? |

For the last row write **[P − N]**. These brackets denote a formal
difference of integrable lower functions, with no evaluation of ∞ − ∞.
On a finite faithful base the equality test is P + N′ = P′ + N.
This is the Grothendieck group of the additive monoid of integrable
lower functions on that base. Its representation by the differences of
the two indefinite integrals is faithful. In Lean the brackets correspond
to `SignedLayer.mk`. One can work entirely with the resulting set function
V ↦ ∫[V] P − ∫[V] N.

In this notation the no-alarm prize is **[1 − 𝟙ₒ U]**. It gives a positive
valuation, even though it cannot be written [f − 0]. That distinction
matters for defining an order, a norm and a conditional expectation.
Allowing an infinite scalar would leave the same problem with this
zero-or-one prize.

Another option is to change which events count as observations.
[Simpson, Examples 6.5 and 6.6](https://pages.jh.edu/rrynasi1/FoundationsOFMath/Literature/Frames%2BLocales/Simpson2012MeasureRandomness%2BSublocales.pdf#page=17)
distinguishes the quotient of Cantor opens from the quotient of Borel
events. The latter is the measure algebra. In it every event has a
complement, so the missing indicator is immediate. This changes the
meaning of an observable test. Related representation results include
[Jamneshan and Tao's strong Lusin property, Proposition 7.4](https://arxiv.org/pdf/2010.00681#page=55)
for bounded random variables in a canonical compact model.

## The L¹ representation and converse Fubini

[The pointfree proof](POINTFREE_L1.md) now identifies the signed classes
with the separated completion of integrable rational clopen tables whenever
every open is a countable join of clopens. A single auxiliary geometric
draw realizes every such class as the average of a continuous game.
The norm is the infimum of expected absolute payments. For this prize
it equals the price, and the bound cannot be attained.

The sampling technique is related to [Vihola's single-term estimators](https://arxiv.org/abs/1512.01022).
[Jacob and Thiéry](https://arxiv.org/abs/1309.6473) study a different
obstruction to nonnegative unbiased estimation, with a universal algorithm
and unknown input distribution.

## What does a fair price converge to?

[The no-alarm martingale](MARTINGALES.md) recovers this prize in L¹.
At every sufficiently late round some quote exceeds 99 cents, yet every
report admits a later quote of zero. Lean proves that a single open of
arbitrarily small probability contains all the exceptions to uniform
stabilization. The limiting prize has no continuous representative on Ran.

For a second finite valuation ν, the cylinder ratios ν(C)/μ(C) give a
martingale. A signed L¹ density exists exactly when these ratios are
uniformly integrable. Domination on cylinders suffices. This works on any
finite base with generating finite observations. Related settings include
[martingales in Riesz spaces](https://arxiv.org/abs/1908.09012)
and [integration on abstract σ-algebras](https://arxiv.org/abs/1101.3762).

## Research directions

The following proposals go beyond the checked results above. The references
give prior work and related settings. No priority claim is intended.

### 1. Can we compare with spatial L¹?

For a finite Borel measure on Cantor space, map rational tables into
mathlib's L¹. The distance formula reduces isometry to simple integral
comparison. Density of finite-prefix functions in the spatial space would
then identify the two completions. The linear isometry to Ran would
transport the comparison to the pointfree quotient.

### 2. Can an arbitrarily safe game still need unbounded losses?

Group the alarm tests into larger finite batches. Choose the first m
batches to miss alarm mass at most exp(−4ᵐ). Batch m + 1 then carries
at most that much new mass. Its ticket costs 2ᵐ⁺¹. For every fixed t > 0
the sum of exp(t 2ᵐ⁺¹ − 4ᵐ) converges. This suggests a game with every
exponential moment finite.

In the opposite direction, a fixed loss cap M would make G + M
nonnegative. Its conditional average over a probability factor is lower.
Taking the positive part after subtracting M from that lower function
should give a lower density for the forbidden prize. A useful next
formalization would prove both statements and separate average tail control
from local control after observing Ada.

### 3. Which valuations admit a derivative?

[Goubault-Larrecq, Theorem 27](https://arxiv.org/pdf/2307.01788#page=22)
gives a Radon–Nikodým theorem for valuations on ω-topological spaces
with a Hahn decomposition condition. A pointfree target is to express
the sign of ν − qμ by testing increments between nested opens. A candidate
positive region H should have nonnegative increments inside H and
nonpositive increments outside, the latter tested between opens above H.
Can one choose these regions as rounded, nested rational cuts on an
abstract σ-frame? The closed prize gives a small exact test case.

**Signed L¹ case proved.** For finite laws on any fitted base, there
is a unique signed density exactly when every μ-null sublocale is
ν-null. No filtration is required. The
[change of law proof](CHANGE_OF_LAW.md) uses complemented sublocales
to construct a limit in L¹. The question above concerns a single lower
function whose strict cuts are opens of the original base.
