# How many labels can disappear under a faithful law?

There are an exact fair-coin exception $p$ and exact exceptions
$m_r\le p$ indexed by all $r\subseteq\mathbb N$ with the following property.
Keep $p$ nonempty and prescribe
$$
          b^*m_r=0\quad\Longleftrightarrow\quad r\in R.
$$

| Allowed change of observations | Possible $R$ |
|---|---|
| Clopen-generated target with a probability preserving every old outer price | All sets of labels |
| Target admitting any faithful law, with no relation to the old law required | Precisely the countable sets |
| Fair-price-preserving coin self-map, surjective on the region lattice | Precisely the countable sets |

In particular, **every countable part of the demand that all labels
disappear while $p$ survives can be met on the coin itself**. The full
demand is impossible in every faithful target. The distinction persists
even if arbitrary coframe maps are allowed in the impossibility claim.

The table concerns these specified tests together. It does not assert
that the constructions in different rows induce the same pattern on
all of $Q$. For full patterns see the [four conditions](SURVIVAL.md)
and the [diagram criterion](DIAGRAM_RECOGNITION.md#survival-with-a-faithful-law).

## A necessary condition using just the order of exact tests

Let $S$ be the proposed survivors in $Q$. Suppose $p\in S$ and
$q_{i,n}\in Q$ for $i\in I$ and $n\in\mathbb N$. Require
$$
 \bigwedge_n q_{i,n}\notin S,\qquad
 p\preceq_S q_{i,n}\vee q_{j,n}\quad (i\ne j).
$$
The second relation says that every surviving test below $p$ has a
surviving refinement below the indicated join.
**Then $I$ must be countable** if the target has principal σ-ideals.
A faithful σ-valuation supplies this hypothesis.

In the target one has a nonzero region $A$ and regions $U_{i,n}$
with $A\wedge\bigwedge_n U_{i,n}=0$ and
$A\le U_{i,n}\vee U_{j,n}$ for distinct labels. This follows from
the [survivor comparison formula](SURVIVAL.md#the-test). The next
argument applies to arbitrary regions in the target.

Take the greatest open $w$ vanishing on $A$. The smallest dense
sublocale of $C_w$ is nonzero and lies below $A$. For each $i$ it
must fail to lie below some $U_{i,n(i)}$. Consequently some
$v_i\nleq w$ satisfies
$$
       A\wedge O_{v_i}\wedge U_{i,n(i)}=0 .
$$
Indeed, failure of the inclusion gives two opens identified on
$U_{i,n(i)}$ with just one below $w$. Use the other as $v_i$.
For fixed $n(i)=n$ any two different labels have $v_i\wedge v_j\le w$.
These opens form an antichain modulo $w$. Principal σ-ideals give
countably many with the same upper bounds. Omitting $v_i$ would make
$v_i\Rightarrow w$ an upper bound of the selected opens, hence of
$v_i$, a contradiction. Take the countable union over $n$.

See [CountableObstruction](../LocaleLean/Integration/CountableObstruction.lean)
and [FailureArray](../LocaleLean/Integration/FailureArray.lean)
(`Failures.countable`, `Order.FailureArray`, `array_countable`).

## The tests

Take independent all-heads events $H_j$ on disjoint coordinate blocks of
length $j+2$. The prices sum to $1/2$. Allocate distinct block indices
to slots $(n,i,b,t)$ where $n$ is a row, $i$ a digit, $b$ one of two
sides and $t\in\mathbb N$. The index of a slot is at least the paired
cell number $\langle n,i\rangle$ and at least $t$. Let $V_{n,i}$ be
the open union of all events in one cell. Define
$$
 p=\bigwedge_{n,i} O_{V_{n,i}},\qquad
 U_{r,n}=\bigvee_{i,t} H_{n,i,r(i),t},\qquad
 m_r=p\wedge\bigwedge_n O_{U_{r,n}} .
$$
Here $r(i)$ is the membership bit of $r$. The first meet requires
infinitely many events, so it has price zero by Borel–Cantelli. If
$r\ne s$, choose a digit $i$ where they differ. In every row
$V_{n,i}\le U_{r,n}\vee U_{s,n}$. Thus $q_{r,n}=p\wedge O_{U_{r,n}}$
gives the preceding obstruction for the set of labels lost.

Two elementary facts make the converse constructions possible.
For a set $T$ of forbidden blocks put $W_T=\bigvee_{j\in T}H_j$.

* The smallest dense part $D_T$ of $C_{W_T}$ is nonzero since
  $\mu(W_T)\le 1/2$. It is contained in $O_V$ whenever $V$ contains
  arbitrarily late events outside $T$. To see density, test a finite
  cylinder. Choose an unused block beyond its coordinates. Flipping
  the bits of this block fixes the cylinder and $W_T$, and the
  translates of its all-heads event cover the whole space.
* For $a\nleq W_T$ and any $r$, one has
  $a\nleq W_T\vee U_{r,n}$ for arbitrarily late rows $n$.
  Otherwise the price of $W_T\vee a$ would be at most the price of
  $W_T$ plus arbitrarily small tails of the convergent series.
  Faithfulness on the coin would give $a\le W_T$.

See [BlockCodes](../LocaleLean/Integration/BlockCodes.lean),
[RareRows](../LocaleLean/Integration/RareRows.lean),
[RowMasks](../LocaleLean/Integration/RowMasks.lean) and
[RowAccess](../LocaleLean/Integration/RowAccess.lean).

## Countably many labels

Assign each label in $R$ to a row, at most one per row. On an assigned
row forbid its chosen side at every digit. Let $T$ be the resulting
set of blocks. The other side of each cell remains available. For
$r\notin R$ every row has a digit where the side chosen by $r$ remains
available. Hence
$$
 D_T\le p,\qquad D_T\le m_r\ (r\notin R),\qquad D_T\nleq O_{W_T}.
$$
For $r\in R$ its assigned row gives $m_r\le O_{W_T}$. Erase precisely
the parts of the single exact null $p\wedge O_{W_T}$. This retains $p$
and all $m_r$ for $r\notin R$ at once. The erasure can be made by
a measured endomorphism of the coin with surjective pullback on regions.

See [ObservedCoin](../LocaleLean/Integration/ObservedCoin.lean)
(`erase`) and [CountableRows](../LocaleLean/Integration/CountableRows.lean)
(`installed`, `coin_iff`, `faithful_iff`).

## Arbitrary sets of labels

Use conditions $(T,a)$ leaving a full side of every cell available,
leaving all sufficiently late rows unused, and satisfying $a\nleq W_T$.
For each $r\notin R$ and each row require that some digit on the
$r$-side remain fully available. A stronger condition enlarges $T$
and shrinks $a$.

Map an observable $u$ to the lower set of conditions with $a\le u$,
taken in the Booleanization of the lower-set frame. This is a σ-frame
map. For a countable cover of $a$ one member meets $a$ outside $W_T$,
so the required refinement is dense. The bottom and binary meet
checks are immediate. No external generic filter is required.

Each cell requirement is dense by the first elementary fact. The same
holds for every $U_{r,n}$ with $r\notin R$. For $r\in R$, strengthen
any condition by forbidding the $r$-side on a fresh late row. The
second fact gives a suitable row. Every other label differs at some
digit, so the availability conditions persist. All further conditions
fail to force $U_{r,n}$ there. The countable union over $n$ of the
opens enforcing such a failure is dense. This kills $m_r$ and keeps
$p$ and every $m_s$ for $s\notin R$ at the top in this auxiliary model.

Finally take the **entire** survivor set of this map and use the
[price-preserving construction](SURVIVAL.md#prices) to realize it on a
clopen-generated logic. Only the survival answers transfer in this step.
A nonzero null can no longer have inverse image equal to the whole space.

See [ForcingMap](../LocaleLean/Integration/ForcingMap.lean),
[RowForcing](../LocaleLean/Integration/RowForcing.lean),
[SurvivalBarrier](../LocaleLean/Integration/SurvivalBarrier.lean)
and `Rows.unrestricted` in [CountableRows](../LocaleLean/Integration/CountableRows.lean).
These are Lean results. Whether the abstract countability condition
together with the four survival conditions suffices in general remains open here.
