# One stream, every bias

Toss a fair coin. How close is the long-run frequency of heads to one
half? In the random locale the strong law gives three different answers
to three versions of this question.

| What can we ask for? | What happens? |
|---|---|
| A later observation within any given tolerance of $1/2$ | An exact open cover, starting at any time. |
| A part where errors greater than $1/4$ recur arbitrarily late | It exists and is dense. Its probability is zero. |
| A deadline after which **every** observation is within tolerance | One bounded extra price gives local deadlines for every accuracy. |

The example also works in reverse. Ask where a stream could still be
random for **every** i.i.d. coin with bias strictly between zero and one.
There is a dense common part. It has mass zero for each coin. It cannot
carry a probability law of its own. It is strictly larger than the
smallest dense sublocale, and we can distinguish infinitely many disjoint
pieces of it by the last time a rare event occurs.

These results are checked in Lean. They are statements about opens and
sublocales. No individual random stream is asserted to exist.

## A witness versus a deadline

Let $a_n$ be the fraction of heads in the first $n$ tosses. At $n=0$
the formal definition gives zero. Every assertion below allows the
starting time to be increased. Write

$$
G_{p,r,N}=\bigvee_{n\ge N}\{|a_n-p|<r\},
\qquad B_{p,r,N}=\bigvee_{n\ge N}\{|a_n-p|>r\}.
$$

Both are open reports. A finite prefix suffices to verify either one.
A single late success is compatible with a still later error.

For bias $p$ and $r>0$, the ordinary strong law implies

$$
\mu_p(G_{p,r,N})=1,\qquad \mu_p(B_{p,r,N})\longrightarrow 0.
$$

[CoinFrequency](../LocaleLean/Integration/CoinFrequency.lean) specializes
mathlib's strong law to the product measure. [FrequencyLaw](../LocaleLean/Integration/FrequencyLaw.lean)
derives these two estimates. This step uses the ordinary space of streams.
The rest of the argument tracks the estimates through the locale maps.

Let $\pi_p$ be the quotient on opens for $R_p=\operatorname{Ran}(\mu_p)$.
An open contains $R_p$ exactly when it has full mass. Hence

$$
\bigvee_{n\ge N}\pi_p\{|a_n-p|<r\}=\top.
$$

All the covers hold on the same space. For example, after the millionth
toss there is locally a finite witness of accuracy $10^{-6}$. The
equation gives no common bound on how long to wait.

### A surprise on the fair random locale

Now fix $p=1/2$. Each $B_{p,1/4,N}$ is dense. One way to see this is to
use another law. If the bias is $1/8$, a frequency within $1/16$ of its
bias is more than $1/4$ away from $1/2$. That success has a full tail
cover for the second coin. Every finite word costs something under the
second law, so the cover is dense on the original Cantor space. Density
passes through the fair quotient since it reflects the zero open.

Every dense sublocale contains the same smallest dense sublocale $D$.
In particular,

$$
D\ \le\ \bigwedge_N\operatorname{open}\bigl(\pi_{1/2} B_{1/2,1/4,N}\bigr).
$$

The right side has outer mass zero by the second estimate. It is dense
and nonempty. More is true. For **every** $0<q<1$, $r>0$ and $N$,
the *same* $D$ lies in $\operatorname{open}(\pi_{1/2}G_{q,r,N})$.
It sees arbitrarily late visits near every interior bias. In particular
no nonzero old report can certify that all future frequencies stay within
$1/4$ of $1/2$.

This illustrates the logical difference between the two estimates.
A mass-one *open* becomes top. A decreasing family of opens whose masses
tend to zero can still have a nonempty meet **as sublocales**. Taking the
interior of the set intersection would lose the distinction.

### How to make eventual accuracy local

Use the decreasing error reports $\pi_{1/2}B_{1/2,1/(k+1),N}$ for all
$k$. The join of their persistent exceptions is still null. By the
[deadline theorem](ALMOST_SURE_LAWS.md#persistent-violations) we can
display one continuous price in $[0,1]$ and obtain increasing clopen
reports $W_i$ covering the refined space. The cost of missing $W_i$ is
less than $1/(i+1)$. For the new map $b$ on opens,

$$
\forall i,\ \forall r>0,\ \exists N,\ \forall n\ge N,\qquad
W_i\le b\bigl(\pi_{1/2}\{|a_n-1/2|<r\}\bigr).
$$

Pick a reciprocal tolerance **strictly smaller** than $r$ to pass from
excluding large errors to certifying strict accuracy. The inverse image
of the entire old persistent exception is empty. All original test
prices are unchanged. The display can use the whole process, so this
gives no finite-prefix stopping algorithm.

See [RandomFrequency](../LocaleLean/Integration/RandomFrequency.lean),
especially `fair_cover`, `all_biases`, `errors_dense`, `errors_null` and
`strong_law_local`.

## What two singular laws share

Return to the original Cantor space. For distinct $p,q$ choose
$0<r<|p-q|$. Being sufficiently close to $q$ forces an error larger
than $r$ around $p$. Hence

$$
R_q\le\bigwedge_N\operatorname{open}(B_{p,r,N}),
\qquad \mu_p^*(R_q)=0 .
$$

The whole second random sublocale has mass zero under the first law.
Interchanging the biases gives the converse. Yet both random sublocales
are dense when the biases are interior. Their intersection contains
the smallest dense sublocale of Cantor space. Every finite word remains
possible there.

Why can't one assign a third probability law on the common part? For
any finite law $\mu$ on a fitted space and $Z\le\operatorname{Ran}(\mu)$,

$$
\mu^*(Z)=0\quad\Longleftrightarrow\quad
\text{there is no probability σ-valuation on the opens of }Z .
$$

A law on $Z$ pushes forward to a law with its random sublocale inside
$Z$. By the [change of law criterion](CHANGE_OF_LAW.md) it has to
respect all $\mu$-null sublocales. Conversely, positive mass permits
normalizing the restriction. In particular two priors agree about
nullity on **every** sublocale of their common random part, even when
they disagree about nullity elsewhere. See
[CommonRandom](../LocaleLean/Integration/CommonRandom.lean) and
[SingularCoins](../LocaleLean/Integration/SingularCoins.lean).

## How much is left after imposing every bias?

Let $C=\bigwedge_{0<p<1}R_p$ and let $D_0$ be the smallest dense
sublocale of the original Cantor space. The result is

$$
D_0<C,\qquad \mu_p^*(C)=0\quad(0\le p\le 1).
$$

For nullity choose any different interior bias and use the preceding
argument. For strictness we can exhibit pieces of $C$ disjoint from
$D_0$. They use the same blocks as the
[unbounded conditional average](../LocaleLean/Integration/UnboundedSections.lean).

Number the tosses from zero. Let $E_n$ be the clopen event that the
$2(n+1)$ tosses beginning at $n$ are all tails. Set

$$
U_k=\bigvee_{n\ge k} E_n,\qquad F_k=\operatorname{closed}(U_k).
$$

$U_k$ is dense. Any prefix can be extended by a suitably late block.
Thus $D_0$ lies inside every $U_k$. The closed survivor $F_k$ describes
no forbidden block starting at or after $k$.

**Each interior coin has full support relative to $F_k$.** Take a finite
prefix with a continuation in $F_k$. Follow that continuation up to a
large time $N-1$, then put a head at coordinate $N-1$. Any forbidden
block starting before $N$ was already avoided or crosses this head.
Conditional on the new prefix, the probability of a later block is at
most

$$
\sum_{n\ge N}(1-p)^{2(n+1)}
\ \le\ \sum_{n\ge N}(1-p)^n < 1
$$

for large enough $N$. The prefix has positive probability. Hence a
positive part of it survives. The blocks may overlap. Only independence
from the fixed prefix and a union bound were used.

Consequently every open of full mass for any interior coin is dense
relative to $F_k$. The smallest dense sublocale of $F_k$, viewed in
Cantor space and denoted by $D(F_k)$, lies inside **all** the $R_p$.
For each $k$ take

$$
L_k=\operatorname{open}(E_k)\wedge D(F_{k+1}).
$$

Each $L_k$ is nonempty. A block of tails through the end of $E_k$
followed by heads witnesses that $E_k$ meets $F_{k+1}$. Relative density
then gives the assertion about $D(F_{k+1})$. The pieces $L_k$ are
pairwise disjoint. Each specifies a different last block, and each
misses $D_0$. All of them are inside $C$, so they still require visits
arbitrarily close to **every** interior frequency.

The ordinary witness in this argument only proves an open meets a
closed set. It supplies no point of $L_k$. See
[SurvivingBlocks](../LocaleLean/Integration/SurvivingBlocks.lean) for the
probability estimate and [SharedSurvivors](../LocaleLean/Integration/SharedSurvivors.lean)
for the strict inclusion, last-block pieces and common-law results.

## Visiting a frequency and being random for its law

Suppose a report must be compatible with randomness for a one-third
coin and a two-thirds coin. Does it force visits near one half?
Does it enforce every probability-one open of the fair coin?

**The first answer is yes. The second is no.** There is a nonempty part
where those visits are compulsory and fair-coin randomness is impossible.

Write $R_p$ for the random sublocale of the coin with bias $p$. For
$0<p<r<q<1$ and every $\varepsilon>0$, Lean proves

$$
R_p\wedge R_q \le \bigwedge_N \operatorname{open}(G_{r,\varepsilon,N}).
$$

Wait until $1/(n+1)<\varepsilon$. There is locally a later reading below
$r$, by recurrence near $p$. Starting from that reading, there is locally
a subsequent one above $r$, by recurrence near $q$. The first crossing
overshoots by at most the contribution of one toss. The proof distributes
intersection with a sublocale over a countable open cover twice. It
requires no point of the common sublocale.

### One test for each missing bias

Fix $r$ in the open unit interval. There is a proper open $U_r$
of full $r$-mass whose closed complement $F_r$ has full relative support
under **every other** interior bias. Full relative support means that
each open meeting $F_r$ meets it in positive measure.

Use disjoint blocks of coordinates $[n_i,2n_i)$. The test rings when
any such block has mean within $\delta_i=\min(r,1/(i+1))$ of $r$, with
strict inequality. It never rings on the all-tails stream. If $a_n$
denotes the ordinary running mean, the block mean is

$$
b_i=2a_{2n_i}-a_{n_i}.
$$

Choose $n_i$ successively so that under $r$ the probability of **any**
error greater than $\delta_i/4$ from $n_i$ onward is below $1/(i+1)$.
Also require $n_i>0$ and $2n_i\le n_{i+1}$. When neither reading has
such an error the block rings. The chance of silence forever is zero.

Under $p\ne r$, put $d=|p-r|/5$. Eventually $\delta_i<d$. Then a ring
requires an error greater than $d$ around $p$ at one of the two readings.
By the strong law, the probability of any sufficiently late ring is less
than one.

Take any open meeting $F_r$. Fix a prefix of a surviving stream long
enough to certify that open, ending just before a sufficiently late
block. Every earlier block is settled. The prefix has positive probability,
and the remaining tests are independent of it. Hence the chance of a
surviving extension is positive. This works separately for each $p$
with the **same** schedule chosen for $r$.

See [CoinBlocks](../LocaleLean/Integration/CoinBlocks.lean) and
[BiasSeparation](../LocaleLean/Integration/BiasSeparation.lean).
The schedule uses existence supplied by the strong law. No computable
rate or finite time for certifying silence is asserted.

### Why closed restrictions suffice

For any family of finite laws on Cantor space and any other finite law
$\nu$, the inclusion $\bigwedge_i R_{\mu_i}\le R_\nu$ holds exactly when
every closed set with full relative support under all $\mu_i$ also has
full relative support under $\nu$.

Start with a σ-ideal $I$ of opens. The clear congruence $\partial_I$
identifies $A,B$ when for every open $W$,

$$
A\wedge W\in I \quad\Longleftrightarrow\quad B\wedge W\in I.
$$

It lies below a sublocale precisely when membership in $I$ respects
the identifications of that sublocale. Every sublocale is the join
of all such clear congruences below it. To separate two unequal opens
in a quotient, pull back a principal ideal containing just one of them.
This works even when there are no prime ideals separating the opens.

On Cantor space every σ-ideal is principal. Its largest open is the
union of all prefix cylinders in it. For $I=\downarrow U$, the condition
$\partial_I\le R_\mu$ says exactly that $\mu(W)=\mu(W\wedge U)$ implies
$W\le U$. This is full relative support on the closed complement of $U$.
The general criterion follows by testing containment on every $\partial_I$.
See [ClearDecomposition](../LocaleLean/Congruence/ClearDecomposition.lean)
and [CommonSupport](../LocaleLean/Integration/CommonSupport.lean).

### A continuum of different probability-zero regions

Take $Z_r=\partial_{\downarrow U_r}$. It is nonempty since $U_r$ is
proper. It lies inside $F_r$, while $R_r$ lies in the complementary open.
Hence

$$
Z_r\wedge R_r=\bot,\qquad Z_r\le R_p\quad(0<p<1,\ p\ne r).
$$

The $Z_r$ are pairwise disjoint. Each has outer mass zero under **every**
coin law, even the degenerate ones. Indeed, for any given law choose a
different interior bias also different from $r$ and use singularity.
None of the pieces carries a probability σ-valuation. Yet every piece
requires arbitrarily late visits near every interior frequency. For
the omitted bias use the crossing argument with two surrounding biases.

For $S\subseteq(0,1)$ write $C(S)=\bigwedge_{p\in S}R_p$. The empty meet
is top. If $r\notin S$ then $Z_r\le C(S)$ witnesses $C(S)\nleq R_r$.
Consequently

$$
C(S)\le R_r\iff r\in S,\qquad C(S)\le C(T)\iff T\subseteq S.
$$

This embeds the reverse powerset of the open unit interval in the
sublocale order. For example, imposing every rational interior bias
still misses every irrational bias as a logical consequence. Density
of the parameter set suffices to approximate all finite tables.
These closed tests detect the missing parameters.

## Questions suggested by the example

* If all interior biases except $r$ are available to a learner, what
  does it mean to approximate $r$ in prediction risk, to represent its
  law, or to certify its exclusion from observed reports? The closed
  condition $F_r$ requires silence forever. No finite prefix witnesses
  it under a full-support coin.
* For stationary processes, which families admit a closed restriction
  separating each omitted law simultaneously from all the others?
* Compare learning a hidden bias with observing a limiting posterior.
  Can posterior oscillation and compatibility of the two laws be separated?
