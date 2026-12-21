# σ-finite prices on observations and on regions

There are two cover hypotheses. A σ-finite observable law admits an
increasing cover by **opens** of finite price. A σ-finite region law
only needs such a cover by **regions**. The first gives the product
decomposition and uniqueness under the filtered condition. The second
suffices for the reconstruction theorem. Neither theorem requires
fittedness or a countable basis. For [existence without any cover](POSSIBLE_PRICES.md)
one uses all finite open restrictions. If even one fitted presentation
exists, [every observable law extends](CONGRUENCE_LAWS.md) in every
presentation.

Throughout $X$ is a σ-frame and $L=\mathcal S(X)$. Write $\operatorname{Ext}(\mu)$
for all σ-valuations $\rho$ on $L$ agreeing with $\mu$ on opens.
For infinite laws the relevant continuity under filtered meets requires
at least one member of finite price. We call an extension with this
property canonical. The theorems here are checked in Lean.

## All extensions form a product

Suppose $0=u_0\le u_1\le\cdots$, $\bigvee_n u_n=1$ and
$\mu(u_n)<\infty$. Write

$$
 D_n=O_{u_{n+1}}\wedge F_{u_n},\qquad
 \lambda_n(x)=\mu(u_{n+1}\wedge x)-\mu(u_n\wedge x).
$$

Each $\lambda_n$ is a finite law. There is an order-preserving and
order-reflecting bijection, in pointwise order on region prices,

$$
 \operatorname{Ext}(\mu)\ \simeq\
 \prod_{n\in\mathbb N}\operatorname{Ext}(\lambda_n).
$$

The forward map takes $\rho$ to the sequence $A\mapsto\rho(A\wedge D_n)$.
The inverse sums the extensions. Thus extensions of the finite differences
can be chosen independently. A full extension exists iff every factor
is nonempty.

The proof needs care because an arbitrary countable join of regions
need not distribute against a fixed region. The $D_n$ are complemented,
so cutting by any one of them preserves joins. For the exhaustion itself
the relative open join law gives

$$
 \rho(A)=\sup_n\rho(A\wedge O_{u_n})
         =\sum_n\rho(A\wedge D_n).
$$

Each finite difference law has carrier below $D_n$, so **every**
extension of it gives the complement of $D_n$ price zero. Its value
on $A$ is already its value on $A\wedge D_n$. This proves the other
inverse identity.

See [Exhaustion.lean](../LocaleLean/Integration/Exhaustion.lean) and
[ExtensionProduct.lean](../LocaleLean/Integration/ExtensionProduct.lean),
`increment_apply`, `product`, `order_iff`, `exists_iff` and `product_cocontinuous`.

## The canonical extension

The following are equivalent for a σ-finite observable law.

1. A canonical extension exists.
2. The [finite implication test](BOOLEAN_EXTENSION.md#a-test-on-the-original-logic-alone)
   passes for every $\lambda_n$.
3. It passes for the finite restrictions $x\mapsto\mu(x\wedge u_n)$
   on one chosen exhaustion.
4. It passes for the restrictions to **all** finite-price opens.

The canonical extension is unique among extensions continuous on filtered
sets with a finite member. It is pointwise greatest among all extensions
and has the value $\sum_n B_{\lambda_n}(A)$ at $A$. All extensions of
$\mu$ are stably σ-continuous. If $\mu$ is strictly increasing on
comparable finite-price opens, **any extension is canonical**. Thus
the test also characterizes unrestricted existence in this case.

To see why continuity passes up from the finite summands, first add
finitely many of them. Infima of the resulting prices over a filtered
family commute with the finite sum by directedness. For a general
filtered family choose one member $C$ with finite price. On the cofinal
part below $C$ the error in cutting by $O_{u_n}$ is at most

$$
 \rho(C)-\rho(C\wedge O_{u_n}).
$$

This follows from modularity. The bound decreases to zero. It gives
the required interchange of the limit and the filtered infimum.
Conversely, cutting by any finite-price complemented element takes
the filtered-meet property to unrestricted cocontinuity.

Under strict increase on comparable finite opens the carrier of the
$n$th restriction is precisely $O_{u_n}$. The restriction of any
extension puts its full price there. The
[finite carrier test](BOOLEAN_EXTENSION.md#one-region-detects-the-largest-error)
then gives the uniqueness assertion locally and hence globally.

See [RegionCut.lean](../LocaleLean/Integration/RegionCut.lean) and
[SigmaFiniteExtension.lean](../LocaleLean/Integration/SigmaFiniteExtension.lean),
`cocontinuous_of_cuts`, `stable_of_open_cover`, `tests_iff`,
`stages_iff`, `local_iff_unique` and `StrictOnFinite.extension_iff`.

## Reconstruction when only the regions have a finite cover

Suppose now that $\rho$ is any σ-finite σ-valuation on $L$. Put
$P=\{A:\rho(A)=0\}$ and $D=\bigvee P$. The intrinsic
[countable-meet test (L)](NULL_CRITERION.md) is equivalent to
reconstruction of $[0,D]$ by the bounded-join ideals of $P$. The full
trace is bijective iff (L) holds and $D=1$. These are the zeros of
$\rho$ itself. There is no assumption that $\rho$ is an outer price.

Let $R$ be the meet of the complements of the complemented zero
regions. For a finite-price region cover $A_i$ define finite laws
on opens by

$$\theta_i(x)=\rho(A_i\wedge O_x).$$

The relative open join law gives σ-continuity of each $\theta_i$
even if the cut $Z\mapsto\rho(A_i\wedge Z)$ on all regions is not
known to be σ-continuous. Then

$$R=\bigvee_i R_{\theta_i}.$$

Indeed $\theta_i$ ignores every complemented zero part by additivity
across the complementary pair. This gives one inclusion. Conversely,
if two opens agree in the measure congruence of every $\theta_i$,
each directed difference $K$ of these opens has $\rho(A_i\wedge K)=0$
for all $i$. The region $K$ is complemented. Hence the $A_i\wedge K$
join to $K$, and countable null closure gives $\rho(K)=0$. This proves
the converse by the definition of $R$.

One finite law has exactly this carrier. Sum the $\theta_i$ with
weights $2^{-i}/(1+\theta_i(1))$. A nested equality of prices is
equivalent to equality in every summand. Consequently the quotient
at $R$ has a faithful finite law. This supplies precisely the interval
needed in the [general coframe proof](NULL_CRITERION.md#the-two-difficult-steps).

See [CountableCarriers.lean](../LocaleLean/Integration/CountableCarriers.lean)
and [SigmaFiniteZeros.lean](../LocaleLean/Integration/SigmaFiniteZeros.lean),
`carrier_combine`, `zeroCore_eq`, `sigma_zero_iff_interval` and
`sigma_zero_trace_iff`.
