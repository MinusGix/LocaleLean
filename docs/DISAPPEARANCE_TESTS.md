# How many observations distinguish null regions?

**Exactly continuum many** disappearance tests are necessary and
sufficient to recover the order of all null regions on random fair
coins. This holds even for distinguishing equality. There is one
fixed dense null region that needs this many answers just to tell
it from its proper subregions. All its nonempty subregions fail to
be exactly isolable.

A change of observations is a σ-frame homomorphism $b:X\to Y$.
Its answer on $A\in\mathcal S(X)$ is whether $b^*A=0$. The target
logic and map can be different in each test. For the upper bound all
the changes can be made by observing prices of bounded payoffs. For
the lower bound the targets need no laws.

## Upper bound and the meaning of the answers

Suppose $X$ is fitted and carries a faithful finite law. For each
[exact exception](EXACT_EXCEPTIONS.md) $q$ choose a bounded payoff
whose price observation removes exactly the regions below $q$.
On a null region $N$ the set of affirmative answers is
$$F_N=\{q\in Q:N\le q\}.$$
These are precisely the nonempty countably complete upper filters
of $Q$, and $N\le M$ iff $F_M\subseteq F_N$, by
[exact reconstruction](EXACT_RECONSTRUCTION.md). On the coin
$|Q|=\mathfrak c$. The same answers also recover the full lattice
by bounded-join completion. This last step reconstructs positive
regions as collections of null pieces. A single positive region
submitted directly to these tests gives no affirmative answers.

See [RemovalCardinality](../LocaleLean/Integration/RemovalCardinality.lean)
(`SigmaValuation.removal_family` and `CantorSpace.NullPieces.removal_upper`).

## Lower bound on the answers for one fixed region

Use the [block construction](EXACT_RECONSTRUCTION.md#how-much-information-is-compressed).
There is an embedding $S\mapsto Z_S$ of all subsets of the reals in
one null interval. Each $Z_S$ is dense and the upper bound has no
nonempty $G_\delta$ part. The formula for $Z_S$ preserves binary
unions as joins. Put
$$
   H=Z_{\mathbb R},\qquad H_r=Z_{\mathbb R\setminus\{r\}}.
$$
Then $H_r<H$ and $H_r\vee H_s=H$ whenever $r\ne s$. A test removing $H$
removes every $H_r$. One which retains $H$ can remove **at most one**
$H_r$, by preservation of binary joins. Thus any list distinguishing
$H$ from all the $H_r$ already has continuum many negative answers on
$H$. There is no assumption that the list works for other inputs.

This argument also gives an adaptive lower bound. On paper, take
the transcript of a deterministic procedure run on $H$. If any
$H_r$ agrees on every query along this transcript, the procedure
makes the same choices and gives the same output on $H_r$.
The transcript theorem itself is checked in
[HardException](../LocaleLean/Integration/HardException.lean)
(`omitted_lt`, `omitted_sup`, `transcript_bound` and
`removal_transcript`).

## More general numerical observations

Even when tests need only distinguish comparable pairs, a fixed
family of monotone binary or extended nonnegative real readings
requires continuum many members. On a single chain take
$$Z_{(-\infty,r)} < Z_{(-\infty,r]}\quad(r\in\mathbb R).$$
Different jumps have ordered, nonoverlapping interiors. A monotone
binary reading can detect at most one. In an extended real reading
every detected jump contains a rational strictly between its values,
and one rational works for at most one jump. Counting these pairs
gives the bound without assuming the continuum hypothesis.

The binary argument applies to the survival answers to arbitrary
changes, since they are monotone. The numerical argument uses only
injectivity on comparable pairs. For [order reflection](NO_EXACT_PARTS.md)
even chain-valued readings with no separability condition require
continuum many coordinates.

See [MonotoneReadings](../LocaleLean/Integration/MonotoneReadings.lean)
(`jump_chain`, `binary_lower` and `price_lower`) and
[RemovalCardinality](../LocaleLean/Integration/RemovalCardinality.lean)
(`removal_lower` and `removal_bound`). For the classification of a
**single** possible answer pattern see [which exceptions survive](SURVIVAL.md).
