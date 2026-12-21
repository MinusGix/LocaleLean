# Recognizing an upper interval with its ambient decisions

Take the coin region lattice $L$. Write $C(M)$ for the Boolean algebra
of complemented elements of a coframe $M$. A **marking** of $M$ is the
set of decisions in $C(M)$ obtained from $C(L)$ under

$$
        L\xrightarrow{x\mapsto T\vee x} [T,1]\simeq M
$$

for some null $T$. Both $T$ and the isomorphism may vary. This is
the information needed to [lift a specified isomorphism](UPPER_EXTENSIONS.md).
In particular a marking covers complemented regions of both signs.
Choosing which regions are [positive observations](ALL_LOGICS.md)
is a further question.

**One can recognize the possible markings using the intrinsic
orders and Boolean algebra alone. And every possible marking works
with every possible price on the same coframe.**

## The recognition test

For a proposed $D\subseteq C(M)$ form

$$
 H_D=\{d\in C(M):d\text{ is small and }C(M)_{\le d}\subseteq D\}.
$$

Smallness says that $d^c$ has [countable meet witnesses](LOCAL_CUTS.md).
Then $D$ occurs exactly under the following three conditions.

1. $M$ has countable hit tests. Each $x>0$ contains a nonzero $u$
   such that $u\le y$ is equivalent to $y$ meeting each member of a
   certain sequence of complemented regions.
2. The family $\{d^c:d\in H_D\}$ generates $M$ by meets.
3. $D$ is a Boolean subalgebra isomorphic to $C(L)$.

In particular **above any one marking only the third test remains**.
The theorem works with any source coframe with complemented meet
basis, Lindelöf dual and countable hit tests, using rare bases.
For the random coin rarity equals nullity. If $M$ is already known
to be an interval in a countably based region lattice, the first
test is automatic by [local reconstruction](LOCAL_CUTS.md).

For necessity, a rare quotient reflects top, so it embeds the Boolean
algebra of complemented elements. For every complemented $a$ disjoint
from $T$, its image is small and every complemented cut under that
image lifts under $a$. Indeed the interval up to its image is
identified with $[0,a]$. These cuts separate by the ambient
complemented basis. Countable hit tests pass to the interval.

### Recovering the base

Take any Boolean isomorphism onto $D$, viewed as
$g:C(L)\hookrightarrow C(M)$. The required map and base have
particularly simple formulas.

$$
 F(x)=\bigwedge_{x\le a^c}g(a)^c,\qquad
 T=\bigwedge_{g(a)\in H_D}a^c .
$$

The difficult implication is that the zero fibre of $F$ has a
greatest element. Here is the argument.

* The local fullness in condition 2 ensures that $g$ preserves
  every existing Boolean supremum. Test a candidate upper bound by
  cutting with $d\in H_D$. Any obstructing subcut there has a
  preimage. In particular $g$ preserves partition sums, so the
  [extension theorem](UPPER_EXTENSIONS.md) gives a coframe map
  with the displayed formula. Its range contains a meet basis of
  $M$, hence it is onto. Its values on complements force it to
  reflect top.
* For $g(a)\in H_D$ one has
  $F(x)\le g(a)^c$ iff $x\le a^c$. For the forward implication
  choose countably many terms of the defining meet by smallness.
  Intersect their opposite cuts with $g(a)$ and disjointify in
  sequence order. They form a partition with sum $g(a)$. All its
  partial sums, including the infinite ones, lift because the
  entire complemented ideal under $g(a)$ is in the range. Thus
  this is a partition upstairs. Soundness shows that $x$ misses
  $a$, since it misses each lifted term.
* Condition 2 now gives $F(x)=0$ iff $x\le T$. For
  $F(x)\le F(y)$ intersect $x$ with the opposite of each
  complemented upper bound $c$ of $y$. Each intersection lies in
  $T$, so $x\le T\vee c$ for every such $c$. Taking meets yields
  $x\le T\vee y$. The converse follows from $F(T)=0$.
  This proves the required comparison on the whole coframe.
  Reflection of top makes $T$ rare.

The base depends on the choice of $g$ only up to ambient
automorphism, by [complemented reconstruction](COMPLEMENTED_RECONSTRUCTION.md).

## Which bases are possible?

Two additional restrictions have order tests.

* **No nonzero exact part.** Require also that $g$ reflect partition
  sums. In the general coframe result exact means a countable meet of
  complemented elements. With fittedness it means a countable meet
  of opens. Every such meet is the complement constraint for a
  disjointified sequence. Its vanishing in the image makes that
  sequence a partition of top. Thus reflection detects exactly
  whether any nonzero such meet is killed. Conversely, given a
  partition in the image, test the countable meet left over inside
  the proposed sum. Test finite discrepancies for disjointness and
  containment in the same way. The resulting characterization does
  not require the target bottom to have countable meet witnesses.
* **No nonzero whole event boundary.** Require $D=C(M)$. On the coin
  this is the second class $\mathcal N_2$ of the
  [overlap hierarchy](OVERLAP_HIERARCHY.md). If $M$ is already an
  interval of $L$, the single remaining test is
  $C(M)\simeq C(L)$ as posets. In particular this works on
  $M=\operatorname{BJI}(\operatorname{SigmaFilter}(Q(T)))$,
  constructed entirely from the order of exact null supersets.
  It decides existence of **some** such presentation. The original
  base need not have this property. All presentations with this
  property are equivalent by an ambient isomorphism.

For a coframe map between coin lattices, reflection of partition
sums is equivalent to injectivity. Here the target bottom does have
countable witnesses, so any nonzero killed region has a nonzero
killed exact envelope. For an upper isomorphism with a coframe lift,
a source base with no nonzero exact parts forces the lift to be
injective. When the target base has no nonzero exact parts this
condition is necessary too. This applies also to lifts specified
only on $Q(T)$.

## Compatibility with probability

Call $\pi$ admissible on $M$ if it is a σ-valuation on the complete
lattice, $\pi(1)=1$ and $\pi(x)=1$ forces $x=1$. The last test
concerns the **top** fibre. There may be many nonzero nulls.

For any $D$ and $\pi$, a marked presentation inducing $\pi$ by the
fair outer price exists iff $D$ passes the recognition test and
$\pi$ is admissible. In one direction the fair law descends through
a null quotient and has a unique region of full price. Conversely
take a realization $F$ for $D$. Restrict the price along $F$ to
the original opens. The coframe restriction theorem gives a finite
law $\nu$ whose price on every $Z$ is $\pi(FZ)$. Its carrier is top
since $\pi$ has unique full region and $F$ reflects top. Thus it is
a faithful probability. The [classification of coin copies](COIN_COPIES.md)
provides an automorphism of the source σ-frame identifying it with
the fair law. Changing the base by this automorphism keeps the range
$D$ and realizes $\pi$. This argument allows the base to move.

For the size, inclusion order and countable closure of these choices
see [the order of markings](MARKING_ORDER.md). Many possible
[unmarked orders](MANY_UPPER_INTERVALS.md) have no full marking.

## Lean sources

* [UpperDecisions](../LocaleLean/Integration/UpperDecisions.lean),
  [DecisionBasis](../LocaleLean/Integration/DecisionBasis.lean),
  [DecisionKernel](../LocaleLean/Integration/DecisionKernel.lean),
  [DecisionProjection](../LocaleLean/Integration/DecisionProjection.lean)
  and `Markings.classify` in
  [UpperMarkings](../LocaleLean/Integration/UpperMarkings.lean).
* [ExactKernels](../LocaleLean/Integration/ExactKernels.lean),
  [ReflectPartitionSums](../LocaleLean/Integration/ReflectPartitionSums.lean),
  [NoTestMarkings](../LocaleLean/Integration/NoTestMarkings.lean),
  [IntervalCuts](../LocaleLean/Integration/IntervalCuts.lean)
  and [CoinUpperRecognition](../LocaleLean/Integration/CoinUpperRecognition.lean).
* `priced_iff` in [MarkingPrices](../LocaleLean/Integration/MarkingPrices.lean)
  includes both directions of compatibility.
