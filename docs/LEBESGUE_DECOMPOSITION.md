# Absolute continuity and singularity on any σ-frame

Let $X$ be a σ-frame and $L=\mathcal S(X)$ its coframe of regions.
Consider **finite** σ-valuations on $X$. An inequality $\rho\le\nu$
means $\rho+\tau=\nu$ for some positive law $\tau$. Equivalently
$\rho$ costs no more on **every increment** of opens.

Write $\mu|A$ for the greatest sublaw of $\mu$ carried by $A\in L$,
and $B_\mu(A)$ for its total, the [Boolean price](BOOLEAN_EXTENSION.md).
On a fitted logic this equals the ordinary outer price. In general the
Boolean price can fail to be a σ-valuation on regions. The following
decomposition and series theorems work even then.

$$
\begin{aligned}
 \nu\ll\mu
 &\iff \forall A\in L,\quad B_\mu(A)=0\ \Longrightarrow\ B_\nu(A)=0,\\
 \nu\perp\mu
 &\iff\text{the only common positive sublaw is zero}.
\end{aligned}
$$

These definitions are independent of a choice of observable presentation
by [congruence transport](CONGRUENCE_LAWS.md). Indeed the two relations
can be read from the order of the cone alone.

## The decomposition theorem

There are unique finite laws $\rho,\tau$ satisfying

$$
 \nu=\rho+\tau,\qquad \rho\ll\mu,\qquad \tau\perp\mu .
$$

They are the greatest sublaws of $\nu$ of the respective kinds.
The projections commute with addition, scaling and restriction to
**any** region. Neither the absolute continuity nor the singularity
test requires a basis, fittedness, a faithful reference or a point
representation.

All the following tests for $\nu\ll\mu$ are equivalent.

1. The Boolean nulls of $\mu$ are null for $\nu$.
2. For every $\epsilon>0$ there is a $\delta>0$ such that
   $B_\mu(A)<\delta$ implies $B_\nu(A)<\epsilon$, uniformly over $A$.
3. Every sublaw of $\nu$ singular to $\mu$ is zero. Equivalently every
   law singular to $\mu$ is singular to $\nu$.
4. $\nu$ is a countable sum of sublaws of $\mu$.
5. There are regions $A_i$ and positive integers $m_i$ with

$$
 B_\nu(C)=\sum_i \frac{B_\mu(A_i\wedge C)}{m_i}
 \qquad\text{for every } C\in L .
$$

**One sequence works simultaneously on all regions.** Equivalently
$\nu=\sum_i(\mu|A_i)/m_i$. No disjointness of the $A_i$ is required.
This is a positive series representation. The statement makes no
claim about realization by a single real-valued observable.

A quantitative form of test 2 is that for each $\epsilon>0$ there is
an integer $n$ such that $B_\nu(C)<n B_\mu(C)+\epsilon$ for all $C$.
Take a prefix of the series whose omitted mass is less than $\epsilon$.
The same argument produces a sublaw bounded by $n\mu$ of arbitrarily
nearly full mass.

## What singularity means here

The exact criterion is

$$
 \tau\perp\mu \iff
 \sup_{B_\mu(A)=0} B_\tau(A)=\tau(1).
$$

Equivalently, $\tau$ is a countable sum of laws whose **individual**
carriers have zero $\mu$-price. The supremum need not be attained.
Write $K_\tau$ for the carrier, the least region of full $\tau$-price.
For a fixed $\mu$ the following are equivalent.

* Every $\tau\perp\mu$ has $B_\mu(K_\tau)=0$.
* Whenever $B_\mu(K_{\tau_i})=0$ for each term of a sequence,
  $B_\mu(\bigvee_i K_{\tau_i})=0$.

For the forward implication give the $\tau_i$ positive weights small
enough to make the sum finite. Its carrier is the indicated join and
it is singular to $\mu$. The converse uses the series representation
of singular laws. The second condition follows if the Boolean price
is a σ-valuation. It can hold even when no extension exists.

### Two tests of the hypotheses

* On the chain of lower rays of the unit interval take length and a
  positive probability mixture of countably many separating threshold
  points. Both laws are faithful. Every point has Boolean length zero.
  The mixture is therefore singular to length. Both carriers are top,
  so neither law gives full price to a null region of the other.
  In particular, even equality of carriers can coexist with singularity.
* On the [tails of the naturals](TAIL_PRICES.md), give positive weight
  to each ordinary point and also to the limit point. The only Boolean
  zero is bottom. Exact singular support follows, but this faithful
  law has no extension, since a finite region law cannot charge the
  limit point.

For the role of a faithful law in the extension problem see
[faithful classes](COUNTABLE_EXTENSION.md#the-order-of-faithful-laws).

## Proof of the decomposition

**Extracting a piece.** Suppose $B_\lambda(C)+d\le B_\nu(C)$ with
$d>0$. By Zorn choose an inclusion-minimal $A\le C$ with that
inequality. Filtered continuity preserves the gap on chain
intersections. For a complemented $D$, if $\lambda|A$ cost more on $D$
than $\nu|A$, passing to $A\wedge D'$ for the complement $D'$ would
retain the gap and strictly decrease $A$. Hence

$$
 B_{\lambda|A}(D)\le B_{\nu|A}(D).
$$

Approximation from above by constructibles gives this for every $D$.
Price comparison on regions is precisely the sublaw order, by testing
$O_y\wedge F_x$ for $x\le y$. Thus $\lambda|A\le\nu|A$. Minimality
also forces the carrier of the difference to equal $A$.

For $r<\nu(1)$ take $\lambda=\mu/m$ with $\mu(1)/m<\nu(1)-r$.
Start at top with the full gap $\nu(1)-\lambda(1)$. We obtain
an $A$ of $\nu$-price greater than $r$ with $(\mu|A)/m\le\nu$.
If no nonzero such piece fits, the selected $A$ has $\mu$-price zero.
This proves the supremum criterion in one direction. Conversely, a
common sublaw of positive mass $s$ would bound every such $\nu$-price
by $\nu(1)-s$.

**Exhausting the pieces.** Starting at $\nu$, remove an available
piece with at least half the supremal available mass. Use zero if
necessary. The remainders decrease to a finite law $\tau$. A nonzero
piece under $\tau$ would give a fixed positive decrement at every
step. Therefore $\tau\perp\mu$. The removed terms add to
$\rho=\nu-\tau$. Their prices add on every region because taking
parts respects addition and prices pass to filtered limits of sublaws.
This proves existence and the series formula for $\rho$.

**Maximality and uniqueness.** If $w\ll\mu$, $\tau\perp\mu$ and
$w\le v+\tau$, then $w\le v$. For $B_\mu(A)=0$ write
$w+u=v+\tau$ and compare at $A$ and $A\vee C$. We have
$B_w(A\vee C)=B_w(C)$ and $B_u(A)=B_v(A)+B_\tau(A)$.
Monotonicity of $B_u$ and subadditivity of $B_v$ give

$$
 B_w(C)+B_\tau(A)\le B_v(C)+\tau(1).
$$

Take the supremum over $A$, then cancel the finite $\tau(1)$.
This proves maximality of the absolutely continuous part. For a
singular sublaw $w$ use the same argument with reference $w$, since
$w\ll w$ and $\rho\perp w$. Maximality implies uniqueness and hence
the commutation statements.

## Generated bands

For a family $H$ put $H^\perp=\{\nu:\forall\mu\in H,\ \nu\perp\mu\}$.
The band generated by $H$ is $H^{\perp\perp}$. The same exhaustion
argument, allowing a different member of $H$ at each step, gives

$$
 \nu\in H^{\perp\perp}
 \iff \nu=\sum_i (\mu_i|A_i)/m_i,\qquad \mu_i\in H,\quad m_i\ge1,
$$

allowing zero terms even for empty $H$. Every membership therefore
has a countable set of witnesses. This yields the
[exact size of a calibrating family](REFERENCE_CALIBRATION.md#how-many-references).

## Lean sources and scope

These are classical Lean proofs. The classical Lebesgue decomposition,
the use of positive regions in Hahn decomposition and the language of
bands are established mathematics. The specific assertions here concern
the increment order and the Boolean price on a σ-frame, including the
case of a discontinuous Boolean price. No priority claim is intended.

* [PositiveRegions](../LocaleLean/Integration/PositiveRegions.lean)
  gives `minimal_gap`, `MinimalGap.domination` and `positive_region`.
* [ExhaustSublaws](../LocaleLean/Integration/ExhaustSublaws.lean) and
  [SingularParts](../LocaleLean/Integration/SingularParts.lean)
  give `exhaust`, `large_piece`, `singular_iff`, `ac_iff_band` and `AC.remove`.
* [LebesgueParts](../LocaleLean/Integration/LebesgueParts.lean),
  [UniformAC](../LocaleLean/Integration/UniformAC.lean) and
  [LawBands](../LocaleLean/Integration/LawBands.lean) give
  `lebesgue`, `ac_iff_series`, `ac_iff_sum`, `AC.bound`, `ac_iff_uniform`,
  `ac_iff_cover` and the projection identities.
* [LawSeries](../LocaleLean/Integration/LawSeries.lean),
  [SingularCarriers](../LocaleLean/Integration/SingularCarriers.lean)
  and [SingularExamples](../LocaleLean/Integration/SingularExamples.lean)
  give `IsSeries.prices`, `IsSeries.carrier_eq`, `singular_iff_series`,
  `exactSingularity_iff`, `singular_faithful` and `allPoints_no_extension`.
* [GeneratedBands](../LocaleLean/Integration/GeneratedBands.lean) gives
  `band_split`, `band_series`, `band_countable` and `band_principal`.
