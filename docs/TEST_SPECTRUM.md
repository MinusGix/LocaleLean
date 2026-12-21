# How many tests specify a null region?

Let $X$ be any fitted σ-frame with a σ-valuation $\mu$, and $A$ a
null region. Write $Q(A)$ for the abstract order of **exact null
supersets** of $A$. Exact means a countable intersection of open
regions. The observations have been forgotten. Nevertheless

> **The order $Q(A)$ determines the least infinite cardinal $\kappa$
> such that $A$ is an intersection of at most $\kappa$ open regions.**

Only the distinction between finite and countable descriptions
has been suppressed. The result requires no countable basis, no
faithfulness and no assumption that nulls generate the lattice.
On the coin, **every infinite value up to the continuum occurs
inside each nonempty exact null region**. The
[product construction](NULL_PRODUCTS.md) gives the witnesses.

## Four equivalent counts

For any poset $P$ put $M_\kappa(x)$ for the following condition.
Given a nonempty family all of whose lower bounds are below $x$,
some nonempty subfamily of size at most $\kappa$ has that property.
When the meet exists, the premise simply says the meet is below $x$.

Call $D\subseteq P$ a generating family if for every $x\in P$ some
nonempty countable $S\subseteq D$ has all its lower bounds below $x$.
On $Q(A)$ this means generation by countable nonempty meets and
upward closure. Here are the equivalent tests for infinite $\kappa$.

| Input | Test |
| --- | --- |
| $Q(A)$ alone | There is a generating family of size at most $\kappa$. |
| $A$ in the null order | $M_\kappa(A)$ holds in that order. |
| $A$ in the entire sublocale lattice | $M_\kappa(A)$ holds there. |
| A fitted presentation | $A=\bigwedge_{i\in I}O_{u_i}$ for $|I|\le\kappa$. |

For a nonempty family $D\subseteq Q(A)$ the generator condition
is equivalent to $\bigwedge D=A$ in the ambient lattice. In one
direction take the countable submeets inside $Q(A)$ and use that
all exact null supersets meet to $A$. In the other direction
$\bigwedge D\le q$ for each $q\in Q(A)$. Each $q$ has countable
meet witnesses, giving precisely the required subfamily of $D$.
This proof works for any [meet basis](EXACT_RECONSTRUCTION.md).

Thus $M_\kappa(A)$ selects generators from all the exact tests.
Conversely if $A$ is the meet of at most $\kappa$ elements with
countable meet witnesses, apply the countable witness property
to each and take the union. The same argument works with the
ambient open supersets, which are complemented and have countable
meet witnesses. Passing between the null order and the whole
lattice uses that the nulls are a lower set. A lower bound of a
nonempty family of nulls is null.

For an arbitrary interval $[A,B]$ test its **bottom** internally.
The analogous description of $A$ is $B\wedge\bigwedge_{i\in I}O_{u_i}$.
Without fittedness the result still holds with complemented cuts in
place of opens. This includes the
[countable presentation criterion](INTERVALS.md). At a point $x$ of
an interval the test is equivalent to the bottom test in $[x,B]$.
Indeed for the nontrivial direction replace a constraint $s$ by
$x\vee s$ and use the coframe identity for arbitrary meets. If $B$
itself has bound $\kappa$, the relative bound at $x$ equals the
absolute one at that scale. First force the lower bound into $B$,
then use the interval test on the constraints cut by $B$.

## A second invariant from the very same order

Let $\chi(A)$ be the coinitiality of $Q(A)$, the minimum number of
exact supersets needed to refine each exact superset by **one**
member. Write $V=Q(A)^{\mathrm{op}}$ and
$W_I=([I]^{\le\omega},\subseteq)$. In particular
$\chi(A)=\operatorname{cof}V$.

We write $U\le_T V$ if there are maps $f:U\to V$ and $g:V\to U$
such that $f(x)\le y$ implies $x\le g(y)$. Hence $g$ sends cofinal
families to cofinal families. This is Tukey reducibility in the
indicated direction.

1. If $Q(A)$ has at most $|I|$ generators, then $V\le_T W_I$.
   Label a generating family by distinct indices. Send a test to
   a countable set of labels witnessing it. Send a countable set
   back to any common refinement of the corresponding generators,
   possible even for the empty set of labels.
2. The reverse $W_I\le_T V$ holds exactly when there are tests
   $(q_i)_{i\in I}$ such that
   $\{i:x\le q_i\}$ is countable for every $x\in Q(A)$.
   A Tukey pair gives these tests on singletons. Conversely send
   each countable set to a common refinement and each test back
   to the displayed countable set. Both arguments only need the
   countable lower bound property.
3. A coinitial family generates. Thus if the least infinite test
   bound is $\kappa>\aleph_0$ then
   $$
     \kappa\le\chi(A)\le\operatorname{cof}W_\kappa.
   $$
   For an exact $A$ the least infinite bound is $\aleph_0$ and
   $\chi(A)=1$ since $A\in Q(A)$.

Both comparisons in 1 and 2 are attained simultaneously by the
[product examples](NULL_PRODUCTS.md). They have the largest
possible coinitial type at their test bound.

## When can the two counts differ?

For an order admitting common lower bounds of countable sets,
an infinite coinitiality $\lambda$ has uncountable cofinality.
Indeed enumerate a coinitial family in order type the initial
ordinal of $\lambda$. If countably many proper initial segments
exhaust it, each fails coinitiality. Choose a missed test for each
and take a common lower bound. No member of the enumerated family
refines that bound. This is a contradiction.

For $|I|>\aleph_0$, a cofinal family in $W_I$ must cover $I$, so
its size is at least $|I|$. At $\aleph_1$ the countable initial
segments suffice. At $\mathfrak c$ the whole order has size
$\mathfrak c$. Hence the two counts agree at either of these
uncountable sizes. If $\kappa$ is uncountable of countable
cofinality, the second count must be **strictly larger**.
Under the hypothesis $\kappa\le\mathfrak c$ the product construction
realizes this gap on the coin. No assertion that such a $\kappa$
lies below $\mathfrak c$ is needed or made.

## Lean sources

* [MeetBound](../LocaleLean/Integration/MeetBound.lean),
  [MeetGenerators](../LocaleLean/Integration/MeetGenerators.lean),
  [BasisGeneration](../LocaleLean/Integration/BasisGeneration.lean)
  and [NullTestSize](../LocaleLean/Integration/NullTestSize.lean)
  prove the intrinsic comparison. The interval and open formulas
  are [IntervalTestSize](../LocaleLean/Integration/IntervalTestSize.lean),
  [RelativeBounds](../LocaleLean/Integration/RelativeBounds.lean)
  and [PositiveTestSize](../LocaleLean/Integration/PositiveTestSize.lean).
* [TestCofinality](../LocaleLean/Integration/TestCofinality.lean),
  [CofinalWitnesses](../LocaleLean/Integration/CofinalWitnesses.lean),
  [SingularTests](../LocaleLean/Integration/SingularTests.lean)
  and [CountableCofinality](../LocaleLean/Integration/CountableCofinality.lean)
  give the Tukey and cardinal bounds. See `strict_gap` in
  [RealizedTestSizes](../LocaleLean/Integration/RealizedTestSizes.lean)
  for their conditional separation. The convention of taking a least
  infinite bound translates the Lean comparisons, stated for every
  infinite $\kappa$, into a single number.
