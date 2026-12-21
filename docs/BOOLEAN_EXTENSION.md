# Extending a finite law from observations to regions

Let $X$ be any σ-frame, $L=\mathcal S(X)$ its coframe of regions, and
$\mu$ a finite σ-valuation on $X$. An extension is a σ-valuation $\rho$
on $L$ with $\rho(O_u)=\mu(u)$. Cocontinuity means preserving nonempty
filtered infima, with **no bound on the size of the family**.

Simpson's [*Measure, Randomness and Sublocales*](mrs.pdf), §7, p. 28,
suggests using Boolean combinations of opens for the extension problem.
The [dense chain obstruction](BEYOND_FITTED.md#why-a-general-extension-theorem-fails)
rules out unconditional existence. Here is a positive result with an
exact domain of validity. Everything in the theorems below is checked
in Lean. The [examples](EXTENSION_EXAMPLES.md) explain why the
distinctions matter. In particular a Dirac law can have extensions
but no cocontinuous one. The [implication test](#a-test-on-the-original-logic-alone)
can be stated without mentioning any regions.

In [congruence order](CONGRUENCE_LAWS.md) the mass lost on imposing
a relation **always** gives a continuous valuation. This gives an
intrinsic test for whether every finite law passes the test below,
and shows that a single fitted presentation suffices in every other
presentation. For infinite prices see [σ-finite laws](SIGMA_FINITE_EXTENSIONS.md)
and [the general classification](POSSIBLE_PRICES.md).

## A test entirely on finite Boolean combinations

A **constructible** region is a finite Boolean combination of $O_u$,
with closed complement $F_u$. Split the law at an open into the two laws

$$x\longmapsto \mu(x\wedge u),\qquad
  x\longmapsto \mu(x\vee u)-\mu(u).$$

Iterating these splits prices every constructible test $C$. Denote
the price by $b(C)$. It is independent of the expression for $C$.
Here is the test, called `FiniteLaw.BooleanContinuity` in Lean.

> For every increasing sequence of constructibles $C_n$ and every
> $r>\sup_n b(C_n)$ there is **one constructible** $C$ above them all
> with $b(C)<r$.

Define the Boolean price of an arbitrary region by

$$B_\mu(A)=\inf\{b(C):A\le C,\ C\text{ constructible}\}.$$

**Extension theorem.** The test is equivalent to each of the following.

1. $B_\mu$ is a σ-valuation.
2. A cocontinuous extension exists. It is then unique among such
   extensions and is stably σ-continuous.
3. For every increasing sequence of constructibles,
   $B_\mu((\bigvee_n C_n)\wedge\bigwedge_n C_n^c)=0$.

If $\mu$ is **faithful**, they are also equivalent to existence of
**any** extension. Every extension is then cocontinuous and unique.
There is a version without sequences in this case. No nonzero sublaw
of $\mu$ may have a rare carrier. Here $A$ is rare if
$A\vee Z=1\Rightarrow Z=1$ for every $Z$.

There is no hypothesis of fittedness, countable basis, spatiality or
atomlessness. The [open overlap criterion (A)](BEYOND_FITTED.md#the-exact-overlap-criterion)
is exactly the further condition for $B_\mu$ to agree with the ordinary
outer price $\mu^*$. In general $B_\mu\le\mu^*$.

See [BooleanContinuity.lean](../LocaleLean/Integration/BooleanContinuity.lean),
[ExtensionOrder.lean](../LocaleLean/Integration/ExtensionOrder.lean),
[CarrierTest.lean](../LocaleLean/Integration/CarrierTest.lean) and
[BooleanDefect.lean](../LocaleLean/Integration/BooleanDefect.lean).

## A test on the original logic alone

Here is the same criterion in terms of what one can observe and price.
Choose two sequences $u_n,v_n$ in $X$. Think of them as rules
$u_n\Rightarrow v_n$. Compute the prices that remain after each
finite prefix of the rules, starting at $n=0$.

$$
\begin{aligned}
 m_0(x)&=\mu(x),\\
 m_{n+1}(x)&=m_n(x)-\big(m_n(x\wedge u_n)-m_n(x\wedge u_n\wedge v_n)\big).
\end{aligned}
$$

**Implication test.** Whenever $\inf_n m_n(1)>0$, there must be
$a,b\in X$ satisfying

$$
 b\le a,\qquad \mu(b)<\mu(a),\qquad
 \forall n,\quad a\wedge u_n\le b\vee v_n .
$$

This asks for a single positive difference, $a$ with $b$ excluded,
on which all the rules hold. The witness only needs positive price.
There is no quantitative approximation condition on it. The test
is equivalent to cocontinuous extendibility, and for faithful laws
to extendibility without qualification.

**Proof.** Let $G$ be a countable meet of complemented regions.
A first equivalent test says that whenever $B_\mu(G)>0$, some
$O_a\wedge F_b\le G$ has positive price. Indeed if an extension is
cocontinuous, the join $D$ of the complements has price strictly
below the total by [the complement calculation](#one-region-detects-the-largest-error).
So does some constructible $H\ge D$. The carrier fails to lie in $H$.
Two tests identified by $H$ therefore have a positive difference in
at least one direction. Take the greater-priced side $a$ of such a
difference and its meet $b$ with the other test. Then
$O_a\wedge F_b$ misses $H$ and lies below $G$.

Conversely, if there is a positive [jump](#where-continuity-can-fail),
write $T=(\bigvee C_n)\wedge\bigwedge C_n^c$ for its positive overlap.
Take a countable meet $H$ of constructible neighborhoods of $T$ with
$B_\mu(H)=B_\mu(T)$. Apply the positive-difference test to
$H\wedge\bigwedge C_n^c$. Any difference found there is complemented
and disjoint from every $C_n$, hence disjoint from their join and from
$T$. Adjoining it to $T$ would increase the price strictly inside $H$,
a contradiction.

To express this test in $X$, write $G=\bigwedge_n(F_{u_n}\vee O_{v_n})$.
Every complemented region has such a representation, by selecting
countably many of its principal constraints using Lindelöfness of a
complemented element in the dual congruence frame. Flatten a countable
collection of presentations into a single sequence. A difference
$O_a\wedge F_b$ lies under the $n$th constraint precisely when
$a\wedge u_n\le b\vee v_n$. Splitting off the violation
$O_{u_n}\wedge F_{v_n}$ gives the recursion for the price under the
first $n+1$ constraints. Cocontinuity of the Boolean price gives
$B_\mu(G)=\inf_n m_n(1)$ even before we know it is a σ-valuation.

See [PositiveCuts.lean](../LocaleLean/Integration/PositiveCuts.lean),
[ImplicationSequences.lean](../LocaleLean/Integration/ImplicationSequences.lean)
and [FiniteImplications.lean](../LocaleLean/Integration/FiniteImplications.lean),
`boolean_iff_positiveCuts`, `countable_conditions`, `remaining_eq`,
`boolean_iff_implications` and `extension_iff_implications`.

## The greatest part of a law carried by a region

Order finite laws by **increments**. Write $\theta\le\mu$ if
$\theta(b)-\theta(a)\le\mu(b)-\mu(a)$ for all $a\le b$. Equivalently
$\mu=\theta+\lambda$ for another finite law $\lambda$. Pointwise
comparison alone would lose control of prices on differences.

The carrier $R_\mu$ has relation
$a\sim b\iff\mu(a)=\mu(a\wedge b)=\mu(b)$. Thus $R_\mu\le A$ iff
$\mu$ factors through the quotient at $A$. Carriers preserve finite
sums as joins. A law with bottom carrier is zero.

**Restriction theorem.** For every $A$ there is a greatest
$\mu_A\le\mu$ such that $R_{\mu_A}\le A$. It satisfies

$$
\begin{aligned}
 (\mu_A)_D &= \mu_{A\wedge D}, &
 (\mu+\nu)_A &= \mu_A+\nu_A,\\
 \mu_A+\mu_D &= \mu_{A\wedge D}+\mu_{A\vee D}, &
 B_\mu(A\wedge O_u)&=\mu_A(u).
\end{aligned}
$$

It preserves nonempty filtered meets in $A$, evaluated at each $u$.
In particular $B_\mu$ is always monotone, modular and cocontinuous,
even when it fails the test. It is zero on $A$ iff no nonzero sublaw
is carried there. It is full on $A$ iff $R_\mu\le A$.

Here are the main steps.

* The displayed open split has sum $\mu$ by modularity and the two
  carriers lie on opposite sides. Splitting a second time, or
  interchanging the sides, gives splits for meets and complements.
  Any $\theta\le\mu$ carried on the first side has zero second
  component. Additivity of splitting in the law then gives maximality
  and independence of the chosen expression.
* Decreasing directed families of finite laws have pointwise infima
  in the increment order. To check continuity from below of an
  infimum, bound its increment from $x_n$ to $\bigvee x_n$ by that
  of one fixed family member. That increment tends to zero.
* Constructible supersets of $A$ are filtered with meet $A$. Principal
  constraints $F_{a\vee b}\vee O_{a\wedge b}$ already suffice. Take
  the infimum of the resulting restrictions. Its carrier is below
  every such constraint and maximality passes to the infimum.
* Maximality gives the iterated restriction identity. For modularity
  first split along a constructible $C$. The portion of $C\vee D$
  outside $C$ is the portion of $D$ outside $C$. Pass to the filtered
  limit over $C\ge A$, using the coframe distributive law for join
  with the fixed $D$.

See [FiniteLaw.lean](../LocaleLean/Integration/FiniteLaw.lean),
[BooleanProjection.lean](../LocaleLean/Integration/BooleanProjection.lean),
[CarriedLaw.lean](../LocaleLean/Integration/CarriedLaw.lean) and
[BooleanPrice.lean](../LocaleLean/Integration/BooleanPrice.lean).

## Where continuity can fail

For increasing complemented $C_n$, put $V=\bigvee_n C_n$,
$G=\bigwedge_n C_n^c$, and $T=V\wedge G$. The coframe law gives
$V\vee G=1$. We have no general right to put $T=0$. In fact

$$B_\mu(V)=\sup_n B_\mu(C_n)+B_\mu(T).$$

This is modularity, using cocontinuity to compute $B_\mu(G)$.
The overlap $T$ is always rare. If $T\vee Z=1$ then $C_n^c\vee Z=1$
for all $n$, so $C_n\le Z$, hence $T\le V\le Z$.

For constructibles, the test says exactly that this jump vanishes.
To pass to any increasing sequence $A_n$, choose constructibles
$C_n\ge A_n$ with excesses at most $\delta_n$ and
$\sum_n\delta_n<\epsilon$. These choices need not be nested.
For $D\ge A_n$, modularity gives
$B_\mu(D\vee C_n)\le B_\mu(D)+\delta_n$. Thus the finite partial
joins of the $C_n$ cost at most $\sup_n B_\mu(A_n)+\epsilon$.
Their join covers every $A_n$. Apply the test to those partial joins
and let $\epsilon$ tend to zero.

The jump formula also explains why the finite laws passing the test
are closed under sums, positive rescaling and passage to sublaws.
A strictly positive mixture passes iff both components do. The
overlap price is additive and nonnegative in the law. See
[ExtensionCone.lean](../LocaleLean/Integration/ExtensionCone.lean).

## One region detects the largest error

For **every** extension $\rho$, cutting by $A$ gives the law
$x\mapsto\rho(A\wedge O_x)$ carried by $A$ and dominated by $\mu$
in increments. Consequently $\rho\le B_\mu$. Equality follows on
complemented pairs by adding the two inequalities.

Equality also follows at every **countable meet** $G=\bigwedge_n C_n$
of complemented regions. Put $D=\bigvee_n C_n^c$. The finite partial
joins in $D$ are complemented and disjoint from $G$. By continuity
from below of $\rho$ we have $B_\mu(G)+\rho(D)\le\mu(1)$. But
$G\vee D=1$, so equality holds and $\rho(G)=B_\mu(G)$.

Every $A$ has such a $G$ above it of the same Boolean price. Choose
constructible approximants decreasing in cost to the infimum and
take their meet. Modularity gives $B_\mu(A\vee D)=B_\mu(G\vee D)$,
so $R_\mu\le A\vee D$. Consequently

$$0\le B_\mu(A)-\rho(A)\le \mu(1)-\rho(R_\mu).$$

The upper bound is attained at $R_\mu$. It vanishes automatically
for faithful $\mu$ since then $R_\mu=1$. For general $\mu$ we get

$$
 \rho\text{ cocontinuous}
 \iff \rho=B_\mu
 \iff \rho(R_\mu)=\mu(1)
 \iff \rho\text{ has a least full-price region}.
$$

Indeed $R_\mu$ is the meet of all full-price regions for $\rho$.
One inequality uses $\rho\le B_\mu$. For the other, every complemented
superset of $R_\mu$ is full for both prices, and these meet to $R_\mu$.

## Returning to the null order

For a cocontinuous finite region law the nulls are recognizable by

$$
 \rho(A)=0\quad\Longleftrightarrow\quad
 \forall Z,\quad R_\mu\le A\vee Z\ \Longrightarrow\ R_\mu\le Z .
$$

For the forward direction use modularity and the full-price criterion.
For the converse take $D$ as above. It must contain $R_\mu$, so
$B_\mu(A)+\rho(D)=\mu(1)$ forces $B_\mu(A)=0$. With $R_\mu=1$
this is ordinary rarity, proving the faithful form of the extension
theorem by the jump formula.

Now take **any finite σ-valuation on regions**, even one failing this
continuity requirement. Let $P$ be its zero regions, $D_0=\bigvee P$.
Apply the [intrinsic countable-meet test (L)](NULL_CRITERION.md)
to the bounded-join ideals of $P$. We obtain

* (L) iff the trace reconstructs $[0,D_0]$, equivalently iff that
  interval and the ideal completion are isomorphic even as unmarked
  orders.
* The full trace is bijective iff (L) holds and $D_0=1$.

The key observation is that the **complemented** zero regions still
correspond exactly to complements containing $R_\mu$. They select
the interval at $R_\mu$, whose quotient has a faithful finite law.
This supplies the two hypotheses of the general coframe argument.
See [RegionNulls.lean](../LocaleLean/Integration/RegionNulls.lean),
`zero_test_iff_interval`, `zero_trace_iff` and
`cocontinuous_iff_least_full`. These statements use the zeros of
$\rho$ itself. The zeros of the ordinary outer price can differ.
