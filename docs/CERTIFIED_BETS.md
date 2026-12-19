# Can you recover probability from the price of evidence?

Suppose the only prices on the board are for bets that pay **if you
can certify a win**. In the [alarm game](INTERIOR_REPRESENTATION.md),
the bet on quiet forever costs zero. Yet the ordinary chance of quiet
forever is at least half. Can you recover that missing probability
without asking for any more kinds of prices?

**Yes, provided you know which bets imply one another and how to combine
them.** In fact the whole ordinary probability law and the logic of
observation are determined by that one price board. This is a statement
about the full family of bets. A single zero quote tells you very little.

## First try it with two boards

Take a Boolean σ-algebra of yes-or-no bets. You can form either win
$A\vee D$, both win $A\wedge D$, the opposite outcome $A^c$, and
countable unions. No space of sample outcomes is required.

Write $p(A)$ for the price of a unit payout on a win and $c(A)$ for
the price of a unit payout on a **certified** win. Assume $p$ is an
ordinary countably additive probability. It prices impossible and sure
bets at zero and one, is monotone, balances the two sides of the
portfolio below, and respects increasing limits.

Call a bet $U$ *full-price* if $c(U)=p(U)$. Two more phrases let us
read the theorem straight off the boards.

| Betting language | Price test |
|---|---|
| $U$ guarantees $A$ up to null differences | $p(U\wedge A)=p(U)$ |
| $A$ adds value to $D$ | $p(D\vee A)>p(D)$ |

**Numerical representation theorem.** The two price boards come from
a fitted random locale generating the whole probability algebra if and
only if they pass all five tests.

### 1. The sure bet

$c(1)=1$. Certifying a sure win costs no discount.

### 2. The portfolio

$$
c(A)+c(D)\le c(A\vee D)+c(A\wedge D).
$$

For ordinary bets both portfolios pay exactly the same. With evidence,
you may be able to certify that *at least one* won even if you cannot
certify which. The alarm and its opposite are an example.

### 3. The best certificate

$$
c(A)=\sup\{p(U)\mid c(U)=p(U),\ p(U\wedge A)=p(U)\}.
$$

Any full-price ticket guaranteeing $A$ offers a way to certify a win.
These offers must account for the entire price. Lean proves that there
is always a **best** ticket, unique up to ordinary null differences.
You may replace the supremum by a maximum in the test.

### 4. Coverage

For every $A$ with $p(A)>0$, find a full-price $U$ costing less than
one such that $p(A\vee U)=1$. Buying $A$ plugs the entire gap left
by $U$. Equivalently, $A$ contains a positive part whose failure
can be certified.

### 5. Separation

Suppose $A,D$ are full-price and $A$ adds value to $D$. Find two
full-price bets $C,E$ such that

$$
p(A\vee C)=1,\qquad p(D\vee E)>p(D),\qquad
p(D\vee(E\wedge C))=p(D).
$$

Read this outside the wins already covered by $D$. There, $E$ can
still win, and it can never win alongside $C$ except on a null event.
Since $A$ and $C$ cover everything, that gives positive evidence for
a part of $A$ where the hedge $C$ fails.

Once $p$ is known to be a probability law, the maximum version uses
only comparisons of prices of individual bets and their finite
combinations. The tests still quantify over every bet. They do not
assume continuity or additivity of $c$.

## What gets reconstructed?

Use $p$ to identify tickets that agree almost surely. The third test
forces $c$ to give identical quotes to such tickets. Write $\Box A$
for the class of the best certificate for $A$.

The first three tests give the entire [interior operator](INTERIOR_REPRESENTATION.md).
The offer rule forces $c\le p$ and monotonicity. For two full-price
bets the portfolio inequality and ordinary balance force both their
union and their intersection to be full-price. Increasing continuity of
$p$ then gives closure of full-price bets under countable unions.
Taking the greatest full-price part of each bet gives $\Box$, with
$c(A)=p(\Box A)$.

The last two tests give closed density and fitness respectively.
The full-price classes form the reconstructed report space. Its law is
faithful, so taking its random quotient changes nothing. Full conditioning
recovers all the event classes. The representation is canonical over those
classes. Distinct names for almost surely identical tickets remain
indistinguishable.

## Now erase the ordinary board

There is a way to fill it back in using only $c$ and the operations on
bets. Let $A_n\downarrow A$ mean a decreasing sequence whose greatest
lower bound is exactly $A$. Then

$$
\boxed{p(A)=\max_{A_n\downarrow A}\;\inf_n c(A_n).}
$$

Why the maximum? A constant sequence always gives $c(A)$. Other
sequences can do better.

* Every sequence gives at most $p(A)$, since $c(A_n)\le p(A_n)$
  and ordinary probability is continuous from above.
* Some sequence gives exactly $p(A)$. Express $A^c$ as a countable union
  of closed pieces, combine the first $n$ pieces and take the complement.
  Each resulting ticket is full-price. The proof also repairs null
  differences so the intersection is literally $A$ on the original board.

For quiet forever the constant sequence gives zero, while the best
sequence gives at least half. The limit can lose evidence. In fact a bet
is full-price exactly when **every** decreasing approximation gives its
certified price in the limit.

For an arbitrary proposed $c$, define $R(c)$ by the same formula with
a supremum. A single board is representable exactly when $R(c)$ is an
ordinary probability and the five tests hold for $(R(c),c)$. In that
case the supremum is attained.

There is also a uniqueness result. Any countably additive probability
$q$ with $q(A)\ge c(A)$ for every bet must dominate the recovered $p$
by the same limit argument. On opposite bets this gives the reverse
inequality too. So **$p$ is the unique probability dominating $c$**.
In particular, if one valid certified board is everywhere at least as
expensive as another, they have the same ordinary law.

## How to fool four tests at once

Consider a ticket that pays half for a win and the other half only for
a certified win. Its price is

$$
d(A)=\tfrac12\big(p(A)+c(A)\big).
$$

This passes the sure-bet and portfolio tests. It has the same full-price
bets as $c$, so coverage and separation survive too. But for quiet forever
it charges at least a quarter, with no positive full-price ticket to
justify that price. The best-certificate test catches the difference.

The [other two coin examples](INTERIOR_REPRESENTATION.md#why-both-tests-matter)
separately violate coverage and separation while satisfying the first
three tests.

## Can a trader expose a violation?

The [Dutch-book games](DUTCH_BOOKS.md) turn the first three rules into
a defense against matched trades. The last two have different roles.
They require the trader to be able to cover an underquote and finance
a resale. Changing who moves first in the resale game tests whether
the opposite answer is observable.

## Lean results

| Source | Main declarations |
|---|---|
| [CertifiedBets](../LocaleLean/Integration/CertifiedBets.lean) | `Pricing`, `Tests`, `Pricing.interior`, `tests_iff` |
| [NumericalRepresentation](../LocaleLean/Integration/NumericalRepresentation.lean) | `pair_iff`, `numerical_iff`, `tests_iff_max`, `Pricing.attained`, `Pricing.unique_ticket` |
| [PriceRecovery](../LocaleLean/Integration/PriceRecovery.lean) | `certified_iff`, `Tests.greatest_limit`, `Tests.unique_dominating`, `Tests.same_law` |
| [BetExamples](../LocaleLean/Integration/BetExamples.lean) | `quiet_limits`, `quiet_recovered`, `refund_not_best`, `trivial_prices`, `streak_prices` |

The representation and recovery proofs are pointfree and use classical
choice. The examples reuse the fair-coin model. See the
[Lean examples](INTEGRATION_API.md#certified-bets).
