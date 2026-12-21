# Learning with a missing model

A coin has an unknown bias $r\in(0,1)$. A learner sees the first $n$ flips
and must quote a bias $q_n$ in a fixed class $S$. It can also give a
separate yes or no answer to the question **does my class contain the
truth?** That answer may change as more data arrive.

Compare two dense classes. In the first, $a$ is fixed and publicly known.
In the second, the learner can quote any rational bias.

| Goal, required at every interior truth | $S=(0,1)\setminus\{a\}$ | $S=\mathbb Q\cap(0,1)$ |
|---|---|---|
| Achieve optimal limiting one-step Brier risk | Yes | Yes |
| Learn prices of all binary questions that settle almost surely under the truth | Yes | Yes |
| Eventually answer membership correctly almost surely | Yes | Impossible |
| Eventually beat a fair guess on membership at each bias | Yes | Impossible |
| Give a conclusive finite refutation when the truth is missing | Impossible | Impossible |
| Learn every open-event price by quoting a member of $S$ when the truth is missing | Impossible | Impossible |

The positive prediction results hold on one probability-one set of
training streams for each $r$. A price always refers to a **fresh**
stream of iid flips with the currently quoted bias held fixed. Predictions
from an adaptive strategy that keeps retraining during that future
experiment would give a different law.

## Diagnosing misspecification

The classification in [ModelTests.lean](../LocaleLean/Integration/ModelTests.lean)
applies even when $S$ fails to be dense. A test gives a binary answer at
each round from a predetermined finite prefix. There is no computability
assumption on the decision tables. The following existence statements
are equivalent.

1. For each $r$, the answers eventually stabilize to the truth of $r\in S$
   almost surely.
2. For each $r$, at every sufficiently late round the probability of a
   correct answer is strictly greater than $1/2$.
3. Both $S$ and its complement are countable unions of relatively closed
   sets in $(0,1)$. Equivalently, both are $G_\delta$.

The threshold in 2 can be beaten by an arbitrarily small margin. The test
in 1 may be different from the one in 2. See `identifies_iff` and
`advantage_iff` in `CantorSpace.Learning`.

**Why a slight advantage is so restrictive.** At each round $k$ the
probability of yes is a continuous function $f_k(r)$, a finite sum of
prefix probabilities. Under 2,

$$
S=\bigcap_N\bigcup_{k\ge N}\{r:f_k(r)>1/2\},
\qquad
S^c=\bigcap_N\bigcup_{k\ge N}\{r:f_k(r)<1/2\}.
$$

Both sets are $G_\delta$. If both sides are dense, Baire's theorem
would give a point in their intersection. This rules out the rational
class, even for a diagnostic that is free to ignore the learner's quotes.

**How to stabilize.** Write $S=\bigcup_i F_i$ and $S^c=\bigcup_i G_i$
using closed sets. At round $k$ measure the empirical frequency $a_k$
after $2^k(k+1)^2$ flips. Chebyshev bounds the probability that
$|a_k-r|\ge 1/(k+1)$ by $2^{-k}$. Hence almost surely only finitely
many readings fail that accuracy. The schedule is deliberately loose.
See [FrequencyRate.lean](../LocaleLean/Integration/FrequencyRate.lean).

Check the first $k+1$ pairs of closed sets in order. A set survives if
it contains a bias within $1/(k+1)$ of the reading. Use the first
survivor, with ties going to the negative side and a default of no.
A closed set containing $r$ eventually survives every time. Each of
its finitely many earlier opponents is closed and misses $r$, so
eventually all of them drop out. This proves stabilization. Almost sure
stabilization implies convergence of the success probability to one.

For the missing bias $a$, a simpler diagnostic says the class fails
when $|a_k-a|<1/(k+1)$. It will eventually be right whether or not
$r=a$. No particular round announces that the last change has happened.

## Learning decisions

[Misspecification.lean](../LocaleLean/Integration/Misspecification.lean)
constructs a proper learner for every dense class. Fix a rounding rule
into $S$ with $|q_n-\widehat r_n|<1/(n+1)$, where $\widehat r_n$ is
the observed frequency. The same rule works at every $r$. The strong
law gives $q_n\to r$ almost surely, and the excess Brier risk is
$(q_n-r)^2$. At a missing truth it stays strictly positive at every
round on every history.

Consider a contract that pays one if the first head arrives on an odd
flip and zero if it arrives on an even flip. There is no fixed deadline.
Each outcome has a finite witness, and their union has probability one
for every interior coin. Its price is $1/(2-r)$ by the geometric series.
Against a fixed offer strictly away from that price the learner
eventually takes the same side as someone who knows $r$.

The general result allows even questions that settle almost surely
**only at the truth**. Let $U,V$ be disjoint opens giving finite evidence
for yes and no. Write $P_p(U)$ for the price under bias $p$ and $R_p$ for
the corresponding random sublocale. Require

$$
R_r\le [U\vee V],\quad\text{equivalently}\quad P_r(U)+P_r(V)=1.
$$

Each strict lower bound on $P_r(U)$ already holds for the part of $U$
certified by some finite prefix length. Its price is continuous, so the
bound persists near $r$. Apply this also to $V$. The interval
$[P_{q_n}(U),1-P_{q_n}(V)]$ then shrinks to the correct price, even if
some quoted laws leave a chance of no verdict. In particular every
strict comparison between two such prices eventually goes the right
way. See `lower`, `Settles.continuousAt` and `Learner.learns`.

**How much stronger is this?** In this one-parameter family, vanishing
excess Brier risk already determines the bias. Conversely, asking
whether the very first flip is heads is a settling question whose price
is the bias. So learning every fixed settling price and learning the
optimal Brier risk pick out the same convergent sequences of iid quotes.
The gain is knowing what decisions that convergence licenses. Diagnosing
membership and certifying a deadline ask for genuinely different information.

### When the question is chosen after training

Let $U_m,V_m$ contain what can be certified by flip $m$. For each
$\varepsilon>0$ and fixed $m$, the same sufficiently late training
stage works for **all** questions satisfying

$$
P_r(U_m)+P_r(V_m)>1-\varepsilon/2.
$$

Their yes prices are then accurate to $\varepsilon$. There are only
finitely many decision tables up to $m$. Uniform control of those
tables and the residual probability gives `uniform_settlement`.
This lets the learner choose among questions after seeing the data,
provided the family has a common high-probability deadline at the truth.

Drop the deadline and even finite tests can be almost maximally
mispriced. For each $p\ne r$ and $\delta>0$ some finite test has price
below $\delta$ at $r$ and above $1-\delta$ at $p$. Its horizon can
depend on $p$.

### One fixed alarm

There is also a single open event $U$ with

$$
P_r(U)<\delta,\qquad P_p(U)=1\quad\text{for every }p\ne r.
$$

Choose a deadline $N_k$ for each accuracy $1/(k+1)$ so that the total
probability under $r$ of ever exceeding a tolerance after its deadline
is below $\delta$. Ring if any deadline is violated. Under any other
bias one of the tolerances is smaller than the separation, and the
alarm rings almost surely. Silence need never have a finite witness.

This alarm is chosen with knowledge of $r$, once for all training
histories and reports. Its finite truncations give the preceding
separation. For iid quotes, convergence of prices for every open is
equivalent to eventually quoting $r$ exactly. All payoffs here lie in
$[0,1]$. See `exists_alarm`, `all_opens_iff`, `finite_separation` in
[Learning.lean](../LocaleLean/Integration/Learning.lean).

## What the pointfree formulation adds

The [simultaneous randomness result](COIN_FREQUENCIES.md#one-test-for-each-missing-bias)
studies a meet. The existence of an admissible model uses a join
$M(S)=\bigvee_{p\in S}R_p$. The two orders go in opposite directions.

$$
M(S)\le M(T)\ \Longleftrightarrow\ S\subseteq T,\qquad
\bigwedge_{p\in S}R_p\le\bigwedge_{p\in T}R_p\
\Longleftrightarrow\ T\subseteq S.
$$

In fact $P_r^*(M(S))=\mathbf 1_S(r)$. If $r$ is missing, a single
null sublocale of persistent frequency errors covers *every* alternative,
including an uncountable family. This avoids any appeal to uncountable
additivity. If $S$ is nonempty, $M(S)$ is still dense. Every open
disjoint from it is empty. The outer mass formula describes the model
class exactly even when no sequence of finite tests can learn that
membership bit. Evaluating the formula requires the law.

There are two ways to see what finite data leave unresolved.

* Every nonempty original open admits training streams on which the
  learner converges to any chosen interior bias (`Learner.any_limit`).
  On $R_r$ every property holding throughout a neighborhood of $r$
  recurs arbitrarily late (`Learner.recurrent`).
* Suppose a test does stabilize correctly almost surely at every bias.
  Fix $r\notin S$ with $S$ nonempty. On $R_r$ the region of infinitely
  many wrong yes answers is **dense, nonempty and null**. Indeed, on
  $R_p$ for any $p\in S$, yes recurs arbitrarily late. The dense
  overlap $R_r\wedge R_p$ inherits that recurrence. This argument
  applies to every successful test (`Test.Identifies.dense_errors`).

With one additional bounded lower price, a refined observer gets
an increasing clopen cover. On each patch there is a deadline after
which the test never says yes again. The same refinement removes
$M(S)$ (`Test.Identifies.local_rejection`).

For forecasting, `local_learning` gives one refinement per truth,
shared by all rounding rules and all report properties holding on a
neighborhood of $r$. Patch $i$ misses probability less than $1/(i+1)$.
The deadline can depend on the patch and property. In both constructions
the extra price uses the generating law and can depend on the whole
stream. A prefix learner has no automatic access to it.

## A next question

Can the observer be chosen **before** the bias is known? One precise
version asks for a single refinement preserving every interior coin
law and making the limiting bias a continuous observable, with local
accuracy deadlines for the empirical reports. A shared refinement
cannot simply erase all competing models while preserving their laws.
It would have to separate their limits. The law-specific results above
leave that issue open.
