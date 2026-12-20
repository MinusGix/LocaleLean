# Which atomic prices define a law?

A join of atoms in a coframe can acquire new atoms. This changes both
the allowed prices and the reconstruction problem. In the setting below
there is a complete weight test. It covers infinite prices.

Let $L$ be a coframe, with atoms $p_i$ listed without repetition.
Suppose **each element of $L$ is a countable join of atoms**. The set
$I$ of all atoms can be uncountable. In particular the hypothesis holds
for the lattice of closed subsets of a $T_1$ space in which every closed
subspace is separable. It also holds in the
[tail example](TAIL_PRICES.md) and for the region lattice of a
[countably based chain](#a-source-of-examples) of observables.

Put

$$
 H(S)=\bigvee_{i\in S} p_i,\qquad
 T(A)=\{i:p_i\le A\},\qquad \overline S=T(H(S)).
$$

These are ordinary topological closures on the point set. An atom
below a finite join occurs in one of the terms by finite distributivity.
Thus $T$ takes finite joins to unions, and it takes all meets to
intersections. Singletons are closed. Since $H(T(A))=A$, the coframe
is exactly the lattice of closed sets of this topology.

## A classification by weights

Let $w_i\in[0,\infty]$ and $c(S)=\sum_{i\in S}w_i$. There exists a
σ-valuation $\rho$ on $L$ with $\rho(p_i)=w_i$ iff

$$
 \text{for every countable } S,\quad c(S)<\infty
 \quad\Longrightarrow\quad
 w_i=0\text{ for every } i\in\overline S\setminus S .
 \tag{1}
$$

When it exists it is unique, and for any countable presentation $A=H(S)$,

$$
 \rho(A)=c(T(A))=c(S).
$$

**Proof.** A finite set of distinct atoms is disjoint, so its join has
price equal to the finite sum. These sums give the lower bound
$c(T(A))\le \rho(A)$. For a countable $S$ take increasing finite parts,
without double-counting repeated indices. By σ-continuity their prices
increase to $\rho(H(S))=c(S)$. The two bounds agree. A new positive
atom would strictly increase a finite sum, proving (1).

Conversely (1) gives $c(\overline S)=c(S)$ for countable $S$, including
the case of infinite total. The formula $c(T(A))$ is modular by finite
union and intersection. For increasing $A_n$ choose countable
generators $S_n$ for each. Their union generates the join, so

$$
 c(T(\bigvee_n A_n))=c(\bigcup_n S_n)
 \le c(\bigcup_n T(A_n))=\sup_n c(T(A_n)).
$$

Monotonicity gives the reverse bound. This proof avoids commuting
intersection with an infinite join of regions.

See [AtomicPresentation.lean](../LocaleLean/Integration/AtomicPresentation.lean),
`countable_sum`, `formula`, `admissible` and the equivalence `laws` in
`SigmaValuation.AtomicPresentation`.

## Three separate continuity and finiteness questions

* **σ-finiteness** means some countable set of finite-weight atoms
  generates the top. One direction takes finite parts of that set,
  the other takes the union of countable generators of a finite-price
  exhaustion. A limit atom may still have infinite weight.
* **Stable σ-continuity** means exactly that positive atoms are
  complemented. Equivalently, some finite law has precisely the same
  zero regions. To see this, stable continuity forces any charged
  atom to detect countable joins. In a countable presentation of the
  top, deleting the atom then gives its complement. Conversely such
  atoms detect joins, so the weighted formula commutes with increasing
  joins even after intersecting with a fixed region. The complemented
  atoms form a countable set, since each must occur in any countable
  presentation of the top. Give the positive ones summable positive
  weights to obtain a finite law with the same zeros.
* **Cocontinuity on filtered families with a finite-price member** is
  automatic. Fix such a member $C$. On any finite list of points,
  some member below $C$ agrees with the meet by filteredness. The
  remaining error is bounded by the weight of points in $C$ outside
  that list, which can be made arbitrarily small.

See [AtomicContinuity.lean](../LocaleLean/Integration/AtomicContinuity.lean),
`sigmaFinite_iff`, `detect_iff`, `stable_iff`, `finite_zeros_iff`
and `cocontinuous`. The last property alone cannot replace stability.

## Zero sets and reconstruction

A set $Z$ of atoms occurs as the zero points of a law iff
$\overline S\subseteq Z$ for each **countable** $S\subseteq Z$.
Necessity follows from (1). For the converse, count the points outside
$Z$, with weight one each. If $S$ has finite cost, its points outside
$Z$ form a finite set. That set is closed, and the rest of $S$ has
closure inside $Z$. Thus (1) holds. All weights are finite, so the
resulting law is σ-finite.

More strongly, **every lower family $P$ closed under countable joins**
is exactly the zero family of some σ-finite law. Take $Z=\{i:p_i\in P\}$.
A region belongs to $P$ iff all its points belong to $Z$, by the
countable presentation hypothesis. This also identifies all its zero
regions in the construction above.

Put $D=\bigvee P$. The following are equivalent.

1. The trace on $[0,D]$ is injective.
2. $D\in P$, or equivalently $P$ has a greatest element.
3. $Z$ is closed.
4. The bounded-join ideals of $P$ reconstruct $[0,D]$ by traces.

An atom in $D$ outside $P$ has the same trace as the bottom. If there
is no such atom, $D$ belongs to $P$. Now $P=[0,D]$ and every ideal in
the proposed completion is principal. In particular, full trace
reconstruction in this setting requires the identically zero law.
This explains why the successful nonzero fair-coin example cannot
have such an atomic presentation.

When $L$ is a σ-sublocale lattice these four conditions are also
equivalent to the intrinsic [meet test (L)](NULL_CRITERION.md).
Apply [σ-finite reconstruction](SIGMA_FINITE_EXTENSIONS.md) to the
realizing law. In particular (L) works even for a given law which is
itself far from σ-finite.

**Uniformly over all σ-finite region laws**, (L) holds exactly when
the point space has countable tightness. This means every
$i\in\overline S$ belongs to $\overline U$ for some countable
$U\subseteq S$. Equivalently every element admits countable subcovers
for arbitrary covers in $L$. For one direction the principle forces
each countably closed $Z$ to be closed. For the other direction,
apply countable selection to a cover by atoms. To see why arbitrary
covers enter, the lower family generated by a cover under countable
joins must contain its own join.

See [AtomicZeros.lean](../LocaleLean/Integration/AtomicZeros.lean) and
[AtomicIdeals.lean](../LocaleLean/Integration/AtomicIdeals.lean),
`possible_iff`, `realize_zeros`, `injective_iff`, `test_iff`, `tight_iff`
and `all_tests_iff`.

## A source of examples

For a countably based chain $X$ of opens, index the atoms by
$x\in X\setminus\{1\}$. The point at $x$ affirms $u$ exactly when
$x<u$. These points distinguish regions. A cut point's kernel is the
clear sublocale for the principal ideal at its threshold, and the
σ-ideals are principal. The closure rule is

$$
 x\in\overline S \iff
 \forall b>x,\quad S\cap[x,b)\ne\varnothing .
$$

Indeed the point belongs to the join exactly when every pair of opens
which straddles its threshold also straddles some threshold in $S$.
For each basic $b$ choose a countable cofinal subset of $S$ below
$b$. Such subsets exist by countable selection of joins of opens,
including the greatest member if attained. Their union generates
$\overline S$, since each $[x,u)$ with $x<u$ contains $[x,b)$ for
a basic $b>x$. Thus every region is a countable join of atoms,
every cover reduces to a countable subcover, and every region law
has a greatest null region.

The weight test now has a **local** form. Every $x$ with $w_x>0$
must satisfy

$$
 \exists b>x,\ \varepsilon>0,\quad
 \forall y\in(x,b),\quad w_y\ge\varepsilon .
$$

If this fails, choose one $y_n>x$ before each basic upper endpoint
above $x$, with $w_{y_n}<2^{-n}$. These points have finite total
and acquire $x$ in their closure, violating (1). Conversely a set
of finite cost omitting $x$ meets such a right neighborhood in only
finitely many points. It cannot acquire $x$ in its closure. The law
is σ-finite exactly when every $[x,b)$ meets the finite-weight cuts.

In particular a finite region law can charge only cuts having an
immediate successor. Otherwise the lower bound forces infinite total.
The [tail chain](TAIL_PRICES.md) illustrates the additional possibilities
at infinite mass.

See [ChainCuts](../LocaleLean/Integration/ChainCuts.lean) and
[ChainWeights](../LocaleLean/Integration/ChainWeights.lean), `closure`,
`spatial`, `reduce`, `presentation`, `countable_selection`, `greatest_null`,
`weight_iff` and `sigmaFinite_iff`.
