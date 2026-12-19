# Can a betting game detect the logic of observation?

An alarm can ring at any time. You can certify a ring. You cannot
certify quiet forever from the original reports. Imagine a trader
offering to buy the alarm bet and pass some of its value on to a
customer. Does it matter whether the customer reveals their existing
position before the trader chooses a hedge?

**Yes.** With the customer's position in view the trader can always
respond to a legal challenge. Commit to the hedge first and the customer
can block every positive bid. Give the trader a continuous display of
the final alarm price, and advance commitment becomes possible.

This difference in the order of play detects exactly whether the
opposite of a full-price bet is observable. It is one part of a
pointfree characterization of all [five price tests](CERTIFIED_BETS.md).

## Three games

Let $p$ be an ordinary countably additive probability on Boolean bets
and $c$ a board of finite nonnegative certified prices. A bet $U$ has
*full price* when $c(U)=p(U)$. A ticket pays one unit on a win. Write
$[A]$ for its payoff, and treat null differences as zero.

| Price tests | Who must have a strategy? | What counts as winning? |
|---|---|---|
| Certainty, portfolio and best certificate | Dealer | Defend both sides of every certificate trade at the posted prices. |
| Coverage | Trader | Lock in a gain against every strict underquote using one full-price hedge. |
| Separation | Trader | Find a positive bid and a profitable resale through two separately solvent desks. |

**The theorem.** The three strategies exist together exactly when the
two price boards arise from a fitted random locale generating the whole
event algebra after identifying null differences.

There is a change of roles here. The first game tests for a Dutch book
at the posted prices. The other two ask which new offers the trader
could exploit with the available evidence. A dealer can pass the first
game while the trader fails either of the others. The last two games
are proposed here as operational interpretations of coverage and fitness.

## Game 1. Match the payouts

Evidence may be built from the sure event and full-price tickets using
finite AND and OR. To support a claim $A$, the evidence $U$ must
guarantee $A$, meaning $p(U\wedge A)=p(U)$. A certified ticket exercised
with evidence $U$ settles on the ordinary event $U$.

The dealer names evidence $d(A)$ in advance for every certificate they
will buy. The trader chooses the claim and a side.

* **Buy the certificate.** Supply any legal evidence $U$. Sell the
  ordinary ticket $U$ at the same time. Both payouts cancel. The trader
  keeps $p(U)-c(A)$.
* **Sell the certificate.** Buy the dealer's named ticket $d(A)$.
  Again the payouts cancel. The trader keeps $c(A)-p(d(A))$.

A successful dealer must therefore attain the best price and defend
against every alternative. The sure event forces certainty. Combining
the dealer's two best tickets by AND and OR, then applying ordinary
price balance, gives the portfolio inequality. Conversely, the first
three price rules guarantee a best ticket for every claim and make every
finite combination of evidence full-price.

There is also a version in which the dealer publishes a settlement
policy respecting truth, conjunction and repeated certification. The
trader may then use **any finite portfolio with real stakes**. Exactly
the same boards are defensible in the two games. With finite quotes,
any failure of the first three rules exposes a two-ticket Dutch book
against every such policy.

For example, take the [half-refund quote](CERTIFIED_BETS.md#how-to-fool-four-tests-at-once)
for quiet forever. The dealer charges at least a quarter, while every
legal supporting ticket has price zero. Sell the claim and buy its
ordinary deliverable. The profit is at least a quarter regardless of
which evidence the dealer names. This tests the quoted contract as a
certificate. A contract explicitly promising a half payout for an
uncertified win would have different settlement rules.

## Game 2. Cover an underquote

A challenger offers the ordinary bet $A$ at a nonnegative asking price
$r$. The trader can buy it once, add one full-price bet $C$ and borrow
one unit. The trader must fund the entire repayment and keep some cash.

$$
[A]+[C]\ge 1,\qquad r+p(C)<1.
$$

Under the first three price rules, **coverage is equivalent to winning
for every $r<p(A)$**. The original coverage condition only asks for
a hedge at $r=0$. To beat an arbitrarily small discount, approximate
$A^c$ from above by decreasing full-price tickets. Their prices tend
to $1-p(A)$. Eventually one costs less than $1-r$.

Conversely, testing the funding inequality on the whole market gives
$p(A)+p(C)\ge 1$. No such strategy can win at or above $p(A)$.
Consequently the precise cutoff of this game recovers the ordinary
price. The coverage proof needs no separation assumption.

## Game 3. Resell through a hedge

The customer names two full-price bets $A,D$ with
$p(D\vee A)>p(D)$. Think of $D$ as the customer's existing position.
The trader bids a positive amount $b$ for $A$. They may sell an upgrade
from $D$ to $D\vee E$ using a full-price $E$. The net receipts from the
upgrade are $p(D\vee E)-p(D)$.

The trader must route the payoff through a full-price hedge $C$. The
first desk owes the second a transfer of $1-[C]$, the payoff of a unit
bond less the hedge. Each desk must balance its own liabilities.

$$
\underbrace{[D\vee E]-[D]}_{\text{upgrade owed}}
\quad\le\quad
\underbrace{1-[C]}_{\text{transfer between desks}}
\quad\le\quad
\underbrace{[A]}_{\text{acquired payoff}}.
$$

The transfer is internal. The right inequality means the first desk
can deliver it from $A$. The left means the second desk can pay for
the upgrade from that transfer alone. The trader must keep a strict margin

$$
0<b<p(D\vee E)-p(D).
$$

The separate checks are essential. If the desks could pool everything
without showing a hedge, taking $E=A$ would always work. The intermediate
claim asks whether the available reports can support the transfer.

Lean proves that the two funding inequalities are precisely

$$
p(A\vee C)=1,\qquad p(D\vee(E\wedge C))=p(D).
$$

That makes the existence of an answer to every challenge exactly the
separation condition. Given a legal spread with positive receipts, bidding
half those receipts suffices. This is a positive bid chosen by the trader.
It does not promise to beat every proposed price for $A$.

### The exact resale value

Once $C$ is fixed, the largest possible receipts from the second desk are

$$
\boxed{c(D\vee C^c)-p(D).}
$$

Indeed, the extra wins of the upgrade must occur where $C$ fails. Hence
the combined ticket $D\vee E$ must guarantee $D\vee C^c$. The best
certificate for that event realizes the bound. The calculation also
reveals a way to defeat an early commitment.

### Why the order of moves matters

| Order | Move 1 | Move 2 | Move 3 |
|---|---|---|---|
| Adaptive | Customer names $A,D$ | Trader chooses $C$ | Trader chooses upgrade and bid |
| Committed | Customer names $A$ | Trader fixes $C$, customer reveals $D$ | Trader chooses upgrade and bid |

Suppose $A$ is full-price and its opposite is not. Once the trader names
$C$, the customer chooses $D$ to be the best certificate for $C^c$.
Then $D\le C^c$ and $p(D)=c(C^c)$. The resale value falls to zero.

Could this response be illegal because $A$ adds no value to $D$?
That would give $A\le D\le C^c$. The first desk already requires
$C^c\le A$, so $C$ would be the opposite of $A$ up to null differences.
But $C$ has full price, contradicting the hypothesis.

Conversely, when the opposite of $A$ has full price, commit to $C=A^c$
and use $E=A$ against every legal $D$. Thus, under the three pricing rules,

$$
\text{advance hedge for }A\quad\Longleftrightarrow\quad c(A^c)=p(A^c)
\qquad (c(A)=p(A)).
$$

With coverage, requiring advance hedges for every full-price bet forces
$c=p$ everywhere. Each event is a countable union of complements of
full-price bets. Under advance commitment all those complements have
full price, and so does their union.

## What fails on the same fair-coin algebra?

| Available reports | Posted prices defensible | Cover every discount | Adaptive resale |
|---|:---:|:---:|:---:|
| Only impossible and sure | Yes | No | Yes |
| Zero and all events containing some initial all-tails cylinder | Yes | Yes | No |
| Original random coin reports | Yes | Yes | Yes |

The first two failures have explicit challenges. Offer the first-tail
bet for free. A trivial hedge is either useless or costs the whole bond.
For the streak reports, take $A$ to be the first-tail bet and $D=0$.
Every two nonzero reports overlap, so no positive upgrade can be
financed through a full-price hedge. In the original game all three
strategies exist, yet the alarm still defeats advance commitment.

## How to read a sure gain without points

For any settlement region $T$, the integrated payoff of $[A]$ is
$p(A\wedge T)$. A gain $G$ is sure when there is one $\varepsilon>0$
such that its integral on **every** $T$ is at least
$\varepsilon p(T)$. All inequalities between payoffs above use these
local tests. This is stronger than having positive average profit.
No point of the random locale has to be chosen.

The general theorems use classical choice. The strategies are existence
results with finitely many positions per play. They need not be computable
from a finite list of quotes. The coin applications reuse the fair-coin
construction.

## Lean results

| Source | Main declarations |
|---|---|
| [DutchBook](../LocaleLean/Integration/DutchBook.lean) | `Book.Sure`, `Book.noBook_iff`, `two_stakes` |
| [CertificateMarket](../LocaleLean/Integration/CertificateMarket.lean) | `dealer_iff`, `dealer_iff_defensible` |
| [HedgeSettlement](../LocaleLean/Integration/HedgeSettlement.lean) | `Book.funds_iff`, `Book.releases_iff`, `Book.resale_sure` |
| [BettingStrategies](../LocaleLean/Integration/BettingStrategies.lean) | `cover_iff`, `resale_iff`, `Game.discount_iff`, `game_iff` |
| [CommittedHedge](../LocaleLean/Integration/CommittedHedge.lean) | `Pricing.best_sale`, `Pricing.bid_iff`, `Pricing.counter`, `Pricing.committed_iff`, `Pricing.all_committed_iff` |
| [DutchBookExamples](../LocaleLean/Integration/DutchBookExamples.lean) | `trivial_block`, `streak_block`, `refund_book`, `alarm_adaptive`, `alarm_after_price` |

See the [Lean examples](INTEGRATION_API.md#betting-strategies).
