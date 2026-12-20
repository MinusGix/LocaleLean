# A finite cover by regions can miss a priced atom

Take as observables the empty set and the tails
$U_n=\{n,n+1,\ldots\}$ of $\mathbb N$. They form a countably
based chain. There is a σ-point $\star$ that affirms every nonempty
open, besides the evaluations at the natural numbers. Write $d_i$
for the latter atoms, and also use $\star$ for its atom.

The σ-sublocale lattice is the lattice of **closed sets of the
one-point compactification of discrete $\mathbb N$**. The additional
point is $\star$. In particular,

$$
 \bigvee_{i\in\mathbb N} d_i = 1,\qquad
 \star\wedge\bigvee_i d_i=\star,\qquad
 \bigvee_i(\star\wedge d_i)=0.
$$

Each $d_i$ is complemented, isolated by the difference of consecutive
tails. The evaluations separate all opens, giving the displayed cover.
If a region misses $\star$, it equates a nonempty tail to the empty
open, so it is contained in a finite initial segment. To compare
regions containing $\star$, it suffices to compare their finite parts.
Any two nonempty opens agree on some tail, leaving that finite comparison
on its complement. This proves that membership of the displayed
points determines order. Conversely a set containing $\star$ is
realized by joining its point atoms. A finite set missing $\star$
is realized in the same way.

See [TailAtoms.lean](../LocaleLean/Integration/TailAtoms.lean) and
[TailSpace.lean](../LocaleLean/Integration/TailSpace.lean),
`TailOpens.missing_iff`, `le_iff` and `closedSets`.

## A continuum of extensions agreeing on the observables

For every $t\in[0,\infty]$ define

$$
 \rho_t(A)=\#(A\cap\mathbb N)+
 \begin{cases}
 t&\star\in A,\\
 0&\star\notin A .
 \end{cases}
$$

All are σ-valuations. Each ordinary point has price one. Their
increasing finite initial segments exhaust the top, so even
$\rho_\infty$ is **σ-finite on regions**. All these laws are
cocontinuous on filtered families with a finite-price member.
They give the same price $\infty$ to every nonempty observable.
There is no finite-price open cover.

* Only $\rho_0$ is stably σ-continuous. Intersect the displayed
  exhaustion with $\star$ to witness failure for $t>0$.
* The zero regions of $\rho_0$ are the empty region and $\star$.
  For $t>0$ just the empty region has price zero. No finite law
  has the latter zero order on this lattice. Any finite law must
  vanish on $\star$ by stable continuity.
* For $t>0$ even **the entire zero family, the observable prices
  and the ordinary point prices together** do not determine $t$.
  In contrast, the [σ-finite observable theorem](SIGMA_FINITE_EXTENSIONS.md)
  gives uniqueness under the same filtered continuity condition
  if an open exhaustion of finite price is available.

This illustrates the direction of Simpson's Lemma 2.10 in
[Measure, Randomness and Sublocales](mrs.pdf). Conditions (10)–(12)
imply σ-finiteness. Here (11) fails for the displayed exhaustion,
although every member is complemented.

## All region laws

For arbitrary weights $w_i=\rho(d_i)$ and $t=\rho(\star)$, replace
the cardinality in the formula by the sum of the ordinary weights
in $A$. The [classification by weights](ATOMIC_REGIONS.md) gives
the following complete list.

| Property | Necessary and sufficient condition |
|---|---|
| The weights give a σ-valuation | $t=0$ or $\exists\epsilon>0,\exists n,\forall i\ge n,\ w_i\ge\epsilon$ |
| The σ-valuation is σ-finite on regions | Every $w_i$ is finite |
| It is stably σ-continuous | $t=0$ |
| It is cocontinuous on filtered families containing a finite-price member | Always |

Indeed if the lower bound fails, for each $k$ pick $i_k\ge k$ with
$w_{i_k}<2^{-k}$. The join of these atoms contains $\star$ although
the total is finite. This forces $t=0$. Conversely the lower bound
makes every set of finite total finite, so no new point can appear
on such a set.

See [TailWeights.lean](../LocaleLean/Integration/TailWeights.lean),
`admissible_iff`, `prices_iff`, `sigmaFinite_iff` and `stable_iff`.

## All observable laws

Write $a_n=\mu(U_n)$ and $r=\inf_n a_n$. Any extension must satisfy

$$
 a_n=\sum_{k\ge n}w_k,\qquad a_n=w_n+a_{n+1}.
$$

The first identity holds even if $t>0$ because the ordinary points
alone generate each open region. If one $a_n$ is finite, the tails of
this summable series tend to zero and $t=0$. Conversely when $r=0$
the recurrence alone guarantees the sum formula by telescoping, even
if some initial values are infinite. Choosing $w_n=a_n-a_{n+1}$ with
$\infty-\infty=0$ gives an extension with $t=0$. The case $r=\infty$
is realized by the family above.

| Question about $\mu$ | Exact test |
|---|---|
| Does an extension exist? | $r=0$ or $r=\infty$ |
| Is there exactly one extension? | $r=0$ and $a_1<\infty$ |
| Does an extension σ-finite on regions exist? | $r=\infty$ or both $r=0$ and $a_0<\infty$ |
| Is the original law σ-finite on opens? | $a_0<\infty$ |

The index in the uniqueness row is intentional. If $a_1<\infty$ all
successor prices can be cancelled, including when $a_0=\infty$.
If $a_1=\infty$, the first ordinary weight is invisible. A transition
from infinite to finite price forces an infinite ordinary weight,
ruling out σ-finiteness on regions.

See [TailPrices.lean](../LocaleLean/Integration/TailPrices.lean) and
[TailExtensions.lean](../LocaleLean/Integration/TailExtensions.lean),
`tail_sum`, `extend_zero_iff`, `extension_iff`, `unique_iff`,
`sigmaFinite_extension_iff`, `open_finite_iff`, `counting_zero_iff` and
`counting_properties`. All tests in the tables are checked in Lean.
