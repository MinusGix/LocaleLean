# Two experiments with the same null pieces

[Random coins](NULL_RECONSTRUCTION.md) admit reconstruction. How much
survives if we keep a fitted probability space and assume explicitly
that every region is a join of null pieces?

**That assumption does not suffice.** The two σ-frames below have
isomorphic orders of null sublocales. In both, every sublocale is a
join of its null parts. The full sublocale lattices differ even as
unmarked orders. Their common bounded-join completion cannot be the
sublocale lattice of **any** σ-frame.

The constructions and the impossibility results have Lean proofs.
They use ordinary countable additivity and classical choice.

## Keep the null modifications

Write $m$ for fair-coin measure on $\Omega=2^{\mathbb N}$. Take

$$
 X=\{A\subseteq\Omega\mid A\text{ is Borel and }
        A=U\text{ almost everywhere for some open }U\}.
$$

Use actual equality of sets, intersection for finite meets, union for
countable joins and $\mu(A)=m(A)$. Every Borel null set and its complement
are tests. Thus every Borel null set is clopen in this logic. If $A$
agrees almost everywhere with $U$, take countably many basic clopens
covering $U$, remove $U\setminus A$ from each, and add $A\setminus U$.
This exhibits $A$ as a countable union of clopens and proves fittedness.

Two tests agree on $R=\operatorname{Ran}(\mu)$ exactly when they
agree almost everywhere. Consequently the ordinary opens induce an
isomorphism between the original random fair-coin σ-frame and the
quotient at $R$. In particular the quotient is countably based and has
no points. [Detection via the random quotient](NULL_SELECTION.md#separation-for-an-arbitrary-finite-fitted-law)
shows that every sublocale of $X$ is the join of its null parts.

For the construction see [AlmostOpen.lean](../LocaleLean/Integration/AlmostOpen.lean).
The specialization, `reports_bijective`, `generated` and `injective`
are in [AlmostCoin.lean](../LocaleLean/Integration/AlmostCoin.lean).

## A lower family closed under every bounded join

Let $P$ be the null order of $X$, $O_U$ the open sublocale for a test
$U$, and $F_U$ its closed complement. Put

$$
 I=\{B\mid B\le O_V\text{ for a single test }V\text{ of price zero}\}.
$$

Given $Z\in P$, choose tests $U_n$ with $Z\le O_{U_n}$ and
$\mu(U_n)\to0$. The **set** $N=\bigcap_n U_n$ is Borel null and hence
a clopen test. One must take care here. The argument does not assert
$Z\le O_N$.

Suppose $B\le Z$ and $B\le O_V$ for a null test $V$. Each difference
$V\setminus U_n$ is Borel null and is identified with the empty test
on $B$. The σ-congruence of $B$ therefore kills their union
$V\setminus N$. Since $V$ is true on $B$, so is $V\cap N$. Thus
$B\le O_N$. This proves the local envelope property

$$
 \forall Z\in P,\quad \exists N\in X,\quad
 \mu(N)=0,\qquad \forall B\in I,\quad B\le Z\Rightarrow B\le O_N .
 \tag{E}
$$

Every family in $I$ with a common bound $Z\in P$ now has *one* null
open upper bound. Its join in $P$ lies below that open and belongs to
$I$. Hence $I\in\mathcal B(P)$. See `local_envelope` and
[`nullOpenIdeal`](../LocaleLean/Integration/NullSplit.lean).

Every evaluation point lies in $I$ because singletons have price zero.
Their join is top, since equality at all streams is actual equality of
tests. Any region realizing $I$ must therefore be top. Yet every member
of $I$ is disjoint from $R$, and $R$ contains a nonempty null piece by
detection. Thus $I$ is proper and unrealizable. In particular $X$
cannot be countably based.

There is an intrinsic description of this very ideal. In
$\mathcal B(P)$ it is **the join of all atoms**. Atoms of the
completion of any lower subset of a complete lattice are principal
ideals of ambient atoms in the subset. Here a null atom must be in $I$
by the splitting below and pointlessness of $R$. Conversely any null
open is the join of its evaluation points, now a bounded join inside
$P$. In the ambient lattice the atoms join to top. This already
excludes an abstract isomorphism with the completion.
See [MissingIdeal.lean](../LocaleLean/Integration/MissingIdeal.lean),
`missing_eq` and `no_iso`.

## Why no σ-frame can have this completion

In every σ-sublocale lattice a meet equal to bottom has a countable
submeet equal to bottom. Equivalently the dual congruence frame is
Lindelöf. The [Lean proof](../LocaleLean/SigmaSublocale/Lindelof.lean)
extracts the countably many relations needed to derive $\bot\equiv\top$.

In $\mathcal B(P)$ intersect $I$ with the traces $T(F_V)$ over
**all** null tests $V$. This meet is bottom. Any member belongs to
$I$, hence lies in some null open, and also lies in its complement.
But for countably many such $V$ their union $U$ is still null. Take a
stream outside $U$. Its evaluation point belongs to $I$ and all the
selected traces. The meet stays nonzero.

The [general argument](../LocaleLean/Integration/NullEnvelope.lean) uses
(E) and works even without points. If a countable submeet suffices,
let $U$ be the countable join of the selected null tests. For any null
test $V$, the piece $O_V\wedge F_U$ lies in the selected meet, so
$V\le U$. Thus the tests have a greatest null open. This is impossible
in $X$, since the null opens cover top. See `not_sublocale_lattice`
in [MissingIdeal.lean](../LocaleLean/Integration/MissingIdeal.lean).

## The two factors of the null order

Every full-price test has a null complement in $X$. In any finite
fitted model with that property, a region disjoint from every null
open lies below $R$, the meet of all full-price opens.

Apply (E) to $Z$ and split it along $O_N,F_N$. The part in $F_N$
misses every null open, since its intersection with any such open is
also below $O_N$. The part in $O_N$ lies in $I$. Conversely $I$ is
disjoint from $R$. Distributivity of finite joins and meets now gives
a unique factorization. For every $Y\ge R$,

$$
 \{Z\in P:Z\le Y\}\simeq
 \{Z\in P:Z\le R\}\times\{B\in I:B\le Y\}.
 \tag{2}
$$

The map from right to left is binary join. This factorization concerns
the **null order**. In particular $I$ has no greatest member here.
See [NullSplit.lean](../LocaleLean/Integration/NullSplit.lean),
`null_split` and `nullSplitIso`.

## Keep only the points on first heads

Let $H$ be the first-heads open sublocale and $Y=R\vee H$. Use the
σ-frame of the quotient at $Y$ with the descended law. This is a fitted
probability space, and every sublocale is again a join of its null parts.
A congruence above $R$ in sublocale order respects the prices. Descent
therefore preserves every outer mass in the corresponding interval.

In (2) the random factor is unchanged. On the second factor prefix
a head to each stream. Its inverse on first heads deletes the first
bit. Both operations pull tests back to tests. The tail has fair-coin
law. To see that prefixing preserves nullity under inverse images,
separate the two first-bit cases, related by the measure-preserving
flip of that bit. The two maps on sublocales are direct images induced
by inverse image on tests. On the retained half their composites are
identities. The part of $I$ below $Y$ lies below $H$, because it is
disjoint from $R$. Thus the two full null orders are isomorphic.

The join of the atoms in the second sublocale lattice lies below $H$.
Indeed an atom of $[\bot,Y]$ meeting $R$ would be an atom of
$[\bot,R]$, which has none. So every atom lies in $H$. This is a
proper bound since a test of price $1/2$ cannot contain $R$. In the
first lattice the atoms join to top. No order isomorphism exists.

The Lean results are `second_generated`, `same_null_order` and
`different_lattices` in [NullTwins.lean](../LocaleLean/Integration/NullTwins.lean).
The direct and inverse images are treated in
[PullbackSublocale.lean](../LocaleLean/PullbackSublocale.lean), including
the full statement of [Simpson](mrs.pdf), Proposition 3.11.

## Symmetries that fail to extend

In (2) at $Y=\top$, act by an arbitrary symmetry $e$ of the random
factor and fix the entire second factor pointwise. An extension to the
ambient lattice would fix every evaluation point. Each open is the
join of its evaluation points, hence would be fixed. Fittedness would
then force the extension to be the identity. Consequently this action
extends **iff** $e$ is the identity. The [bit constructions](OBSERVABLE_RECOGNITION.md)
give at least continuum many different nonextending symmetries.
See [Nonextension.lean](../LocaleLean/Integration/Nonextension.lean),
`extends_iff` and `many_nonextending`.

## An exact positive result for the same class

Let a finite fitted law have local envelopes (E) and suppose every
full-price open has a null open complement. The following conditions
are equivalent.

1. Every meet equal to bottom in $\mathcal B(P)$ reduces to a countable
   submeet equal to bottom.
2. There is a greatest null open.
3. $R$ is closed.
4. $R$ is complemented in the sublocale lattice.
5. $\mathcal B(P)$ is order isomorphic to $[\bot,\bigvee P]$.
6. $\mathcal B(P)$ is order isomorphic to the sublocale lattice of some
   σ-frame.

The test in 1 only involves the original poset. When it passes, the
isomorphism in 5 can be taken to be the canonical trace. With detection,
the interval is the entire lattice. When it fails, 6 fails even with no
marking requirement.

The argument above proves $1\Rightarrow2$. If $U$ is the greatest
null open, $F_U$ is disjoint from every null open and contains $R$,
so $R=F_U$. Closed sublocales are complemented. For $4\Rightarrow5$,
the complement $K$ of $R$ has zero mass. Thus every part of $K$ is
already in $P$. The remaining summand $[\bot,R]$ has countable selection
from the faithful quotient valuation. For any ideal, the $K$ component
of its join is an allowed bounded join. On the $R$ component use countable
selection on generators as in the original proof. The two components
recombine by finite distributivity. This implication uses neither (E)
nor the hypothesis on full-price opens. Finally any interval
$[\bot,D]$ is the sublocale lattice of the quotient at $D$, and all
such lattices satisfy 1.

See [ComplementedSelection.lean](../LocaleLean/SigmaSublocale/ComplementedSelection.lean)
for the abstract splitting argument and
[ComplementedRandom.lean](../LocaleLean/Integration/ComplementedRandom.lean)
for `randomComplementInterval`, `completion_lindelof_iff`,
`completion_interval_iff` and `completion_iff`. The six-way statement
combines these checked implications. [The general criterion](NULL_CRITERION.md)
proves the equivalence of 1, 5 and 6 for **all** laws on fitted
σ-frames. Its proof allows an uncomplemented random part.

## One null order and three different failures

The same abstract null order supports all three ways for the trace to
fail to be a bijection. Each row below is a fitted **probability** space.
In every row the join of the null pieces is top.

| Space | Trace injective | Trace onto |
|---|---|---|
| Almost-open tests $X$ | Yes | No |
| Disjoint sum of the random quotient and the actual Borel sets | No | Yes |
| Disjoint sum of $X$ and the actual Borel sets | No | No |

Thus a cover of the whole space by nulls need not generate the parts
of that space by nulls. The join of *all* nulls is top in the second
and third rows, yet a nonempty sublocale has no nonempty null part.
A fourth row with both answers positive is impossible for this order,
by (L). This also distinguishes the individual questions from the
joint one. For a fitted presentation known to have $D=\top$, the
joint answer is a property of $P$ alone.

### The actual Borel component

Let $M$ consist of **all** Borel subsets of the streams, retaining actual
equality. Use fair-coin measure. In any Boolean σ-frame, every outer-null
sublocale lies below a null open. Indeed write its cheap open neighborhoods
as closed sublocales using the Boolean complements. Their countable meet
is closed, hence open again, and has zero mass by monotonicity.

This makes the trace surjective. For $p\le k(I)$ null, choose a
complemented null bound $c$ for $p$. The restriction
$k(I)\wedge c=k(I\cap T(c))$ belongs to $I$ by bounded closure, so
$p\in I$. The same proof works with any cofinal supply of complemented
nulls. On a Boolean σ-frame (L) holds exactly when the null opens have
a greatest member. This fails for $M$, where singletons are null
and the evaluation points join to top. See
[BooleanNulls.lean](../LocaleLean/Integration/BooleanNulls.lean).

The entire null order of $M$ is isomorphic to the ideal $I$ above,
considered as an ordered family of pieces in $X$. Restrict congruences
along the inclusion $X\to M$. A region below a null open $O_N$ is
completely determined by this restriction, since every Borel set cut
down to $N$ is a null test of $X$. Conversely, given such a region of
$X$, declare two Borel sets equivalent exactly when their cuts by $N$
are equivalent there. This proves surjectivity as well. In particular
this argument concerns all sublocales, including those without points.
See [ActualEvents.lean](../LocaleLean/Integration/ActualEvents.lean),
`nullIso`.

### Keeping the two components separate

Write $P_R$ for the null order of the faithful quotient at $R$.
By (2) the original input is $P_R\times I$. Put half the probability
on the random quotient and half on $M$ in a disjoint sum. Its null
order is again $P_R\times I$. The following product rules explain why.

* A congruence on pairs of opens is determined by its restrictions
  along $(u,0)$ and $(0,v)$. The regional lattice is the product of
  the two regional lattices. Fittedness passes to this sum.
* The outer mass of a pair is the average of the two outer masses,
  by independent choice of the two open neighborhoods.
* Every bounded-join ideal of a product of posets with bottom is a
  rectangle. Each $(p,q)$ is the join of $(p,0)$ and $(0,q)$.
  Projection of a least upper bound gives a least upper bound in each
  coordinate. The trace map is therefore the product of the two traces.

The factors are proved in [DisjointSum.lean](../LocaleLean/SigmaSublocale/DisjointSum.lean),
[IdealProduct.lean](../LocaleLean/SigmaSublocale/IdealProduct.lean) and
[DisjointLaws.lean](../LocaleLean/Integration/DisjointLaws.lean).
The second row now follows. Its lattice differs from that in the first
row even as an unmarked order. Its atoms all lie in the second summand
since the first summand has none. See
[OppositeTraces.lean](../LocaleLean/Integration/OppositeTraces.lean),
`same`, `cover`, `opposite` and `different`.

Finally $I\simeq I\times I$. Split each piece by first heads and
first tails. The prefix argument above compresses $I$ onto the heads
factor, and flipping the first bit interchanges the factors. Thus
$P_R\times I$ absorbs an extra copy of $I$. Put equal probability on
$X$ and $M$ in a disjoint sum. It has the same null order, inherits
the missing ideal from $X$ and the failure of separation from $M$.
See [ThreeTraces.lean](../LocaleLean/Integration/ThreeTraces.lean),
`square`, `same`, `cover`, `neither` and `never_bijective`.
