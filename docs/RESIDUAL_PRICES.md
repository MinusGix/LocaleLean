# Joint prices for unbounded laws

Let $X$ be a σ-frame, $L=\mathcal S(X)$ its region lattice and
$\mu$ any σ-valuation on $X$. Write $O_x,F_x$ for the open and
closed regions associated to $x$. We seek all σ-valuations $\rho$
on $L$ with $\rho(O_x)=\mu(x)$. Prices may be infinite and there
is no continuity requirement on filtered meets.

The [single-region price test](POSSIBLE_PRICES.md) starts with the
finite opens. This note gives a **simultaneous parameterization**
when the σ-ideals of $X$ are principal. That holds if $X$ has a
countable basis, if it has a faithful finite law, or if the
[complemented regions satisfy the countable chain condition](COUNTABLE_EXTENSION.md).
The last condition also removes all choice of finite patch extensions.

## Two independent choices

A patch is an open $u$ with $\mu(u)<\infty$. Define

$$
 R=\bigwedge_{u\ \mathrm{patch}}F_u,\qquad
 m_0(x)=\sup_{u\ \mathrm{patch}}\mu(u\wedge x).
$$

The following two sets of choices are independent.

1. A compatible family of extensions $\rho_u$ of the finite restrictions
   $x\mapsto\mu(u\wedge x)$. Compatibility means
   $\rho_v(A\wedge O_u)=\rho_u(A)$ whenever $u\le v$. Put
   $m(A)=\sup_u\rho_u(A)$. Then $m(O_x)=m_0(x)$ for every choice.
2. A σ-valuation $\theta$ on the **interval** $[0,R]$, required only
   to satisfy
   $$
     \theta(O_x\wedge R)=\infty
     \quad\text{if }\mu(x)=\infty\text{ and }m_0(x)<\infty .
   $$

The formula is

$$
 \boxed{\rho(A)=m(A)+\theta(A\wedge R)\quad(A\in L).}
$$

For any $X$ this gives an injection from the product into the space
of extensions, preserving and reflecting pointwise order in both
coordinates. **If every σ-ideal of opens is principal it is a
bijection.** The two coordinates of an extension are then
$\rho_u(A)=\rho(A\wedge O_u)$ and $\theta(B)=\rho(B)$ for $B\le R$.

The proof uses the special fact that intersection with $R$ preserves
countable joins. This follows from the [closed meet test](POSSIBLE_PRICES.md#the-contribution-of-the-remainder).
Thus the second term is a σ-valuation. It vanishes on every patch.
The condition on $\theta$ is exactly what remains to check on opens
of infinite price. The first term vanishes on $[0,R]$, so both
coordinates can be read back. Coordinatewise comparison implies
pointwise comparison by the formula, and the reverse follows by
reading back.

For surjectivity use the σ-ideal of opens covered by countably many
patches. Its generator $v$ satisfies $R=F_v$. Cutting by $O_v,F_v$
splits any price into a sum. The first summand equals $m(A)$ by
countable continuity along the cover. This works even at infinite
prices.

## The single-region range, without a filtered continuity assumption

Assume the principal-ideal condition and fix a choice of the first
coordinate. A region $A$ is *compatible* if, for every patch $u$,

$$
 O_x\le A\vee O_u\quad\Longrightarrow\quad \mu(x)<\infty .
$$

Set $B=A\wedge R$. The possible prices at $A$ among extensions with
this first coordinate are exactly as follows, reading the first
applicable row.

| Condition | Possible values |
|---|---|
| Incompatible, or $m(A)=\infty$ | $\{\infty\}$ |
| $B=0$ | $\{m(A)\}$ |
| $[0,B]$ admits a probability σ-valuation | $[m(A),\infty]$ |
| Otherwise | $\{m(A),\infty\}$ |

For necessity use the joint formula. Any positive finite excess
gives a probability by restricting $\theta$ to $[0,B]$ and normalizing.
For sufficiency, the [minimum construction](POSSIBLE_PRICES.md#existence-and-uniqueness)
attains $m(A)$ when it is finite and $A$ is compatible. To add
an arbitrary increment, extend the interval probability by infinity
off the interval, cut by $R$, multiply and add. This changes none of
the patch prices. The extension taking infinity outside the countably
covered regions supplies the infinite endpoint for $B\ne0$.

There is a useful distinction for any complete lattice, independently
of the extension problem. A region $B$ has positive finite price under
some possibly infinite law iff $[0,B]$ admits a probability. If one
imposes preservation of filtered meets having a finite-price member,
the corresponding condition is that the interval admit a
**cocontinuous** probability. Restriction and normalization prove
necessity, and padding with infinity proves sufficiency. For the
filtered check a family with a finite-price member has a cofinal
subfamily below that member. These interval tests concern laws on
the regions **inside** $B$. A law on the quotient σ-frame of
observations at $B$ is a different object.

In particular, for the [filtered range theorem](POSSIBLE_PRICES.md#the-contribution-of-the-remainder)
the third row uses the cocontinuous version of the interval test.
This formulation needs no global auxiliary valuation.

## When the complemented regions satisfy the chain condition

In this case the preceding parameterization and table require only
$\mu$. A compatible family exists iff the Boolean price of each finite
restriction vanishes on all rare regions. This is equivalent to the
[local implication tests](SIGMA_FINITE_EXTENSIONS.md). If any one
fails there are no extensions. If they pass the first coordinate is
forced, with

$$
 m(A)=\sup_{u\ \mathrm{patch}} B_{\mu|O_u}(A).
$$

All variation is exactly the choice of $\theta$ above. Uniqueness
holds iff every compatible $A$ of finite $m(A)$ misses $R$. In
particular a σ-finite law on the **observations** has exactly one
extension if it passes the local tests. These conclusions need no
faithful extendible reference.

In the random coin example, $[0,B]$ has a probability precisely for
a nonrare $B$. A positive finite charge implies that the quotient at
$B$ carries a probability. Conversely the [reference price](POSSIBLE_PRICES.md#why-the-null-order-suffices-for-the-last-distinction)
charges each nonrare $B$ positively and finitely. Both versions of
the interval test agree here.

## Lean sources

* [IntervalCharge](../LocaleLean/Integration/IntervalCharge.lean)
  gives `interval_probability_iff`, `interval_continuous_iff` and
  `chargeable_iff_interval`.
* [ResidualParameters](../LocaleLean/Integration/ResidualParameters.lean)
  gives `glue_apply`, `glue_patch`, `glue_residual`, `parameters` and
  `parameterEquiv`.
* [ResidualPrices](../LocaleLean/Integration/ResidualPrices.lean)
  gives `glue_le_iff`, `increment_price`, `PatchFamily.price_finite_iff`
  and `PatchFamily.price_infinite_iff`.
* [CountableRange](../LocaleLean/Integration/CountableRange.lean)
  gives `ChainCondition.principal`, `exists_iff_rare`, `unique_iff`,
  `unique_sigmaFinite`, `residualEquiv` and the unrestricted price tests.
