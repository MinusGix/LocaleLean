# Exactly how many agreement queries select the coin logic?

Fix the reconstructed random coin lattice $L$, with all its fair
prices if desired. Let the unknown $S$ be any
[observable family](ALL_LOGICS.md). A query can specify **any**
σ-valuation $p$ on $L$ and receive both complete sets

$$
 \begin{aligned}
 E_S(p)&=\{q:q|_S=p|_S\},\\
 Z_S(p)&=\{q:\forall C\in S,\ q(C)=0\iff p(C)=0\}.
 \end{aligned}
$$

The answers can be enormous. We count the queries, with no bound on
the size of the reply or on the reasoning allowed after it. Let
$\mathfrak c=2^{\aleph_0}$.

**Exactly $\mathfrak c$ queries are necessary and sufficient.** The
same count holds with either answer alone. It also holds if one can
ask only yes/no questions of whether two specified region
**probabilities** agree about observable zeros. With probabilities
alone, equality of numerical prices on all observables would just
test equality of the two laws.

The number of possible families $S$ is $2^{\mathfrak c}$. A cardinal
count of families alone would give no adequate lower bound for queries
returning entire classes. The proof instead keeps all the answers
unchanged under many different choices of $S$.

## The upper bounds

Every observable is complemented. For each complemented $C$, ask
about the principal law that vanishes on $\downarrow C$ and is
infinite elsewhere. Either reply tells whether every zero–infinity
law in the answer also vanishes at $C$. By
[null agreement](NULL_AGREEMENT.md) that one bit detects $C\in S$.
There are $\mathfrak c$ complemented regions. For the upper bound
they are $G_\delta$ in the original fitted presentation and hence
admit countable codes.

For probabilities take the outside laws $p^A,p^B$ for all complemented
$B<A<1$. Membership of $A$ is equivalent to disagreement of these
two laws for every such $B$. The lower bound below applies even to
replies giving entire probability classes, so both catalogs of queries
have size exactly $\mathfrak c$.

## A single response leaves many filter choices

Use the [limit and row presentations](REGULAR_PRESENTATIONS.md).
In the fully separated presentation each observable is a pair $(x,r)$
of one limit open and a sequence of row opens. For a filter $F$ the
permitted pairs form $X_F$. Agreement with $p$ on $X_F$ always
fixes every row price, by testing $(0,r)$. A price at $(x,0)$ is
visible if for some $D\in F$ the row test charging $x$ on $D$ and
zero elsewhere has finite price. In that case also test $x$ at the
limit and cancel the finite row price.

Conversely, to determine the whole agreement class it suffices to
record which members of a **countable basis at the limit** have this
visibility. For an admitted $(x,r)$, infinite row price already
forces the total. At finite row price, take the basic elements $b$
below $x$ with $\{n:b\le r_n\}\in F$. They generate $x$ by the
admission condition. Their finite joins still have finite row
witnesses, and increasing finite joins suffice by countable
continuity. This proves the transfer of agreement when all recorded
visibilities are preserved.

For the zero reply repeat the same step on the binary law with the
same zeros as $p$. Indeed $q\in Z_S(p)$ iff the binary version of
$q$ belongs to the price class of the binary version of $p$.

## A fixed family with a full set of alternatives

Index generators by subsets $a$ of the naturals. On the countable
set of pairs $(U,V)$ of finite sets, the generator for $a$ forbids
the observations with $U\cap a=V$. For any finite list of other
indices one can choose $U$ separating $a$ from all of them. Taking
$V=U\cap a$ proves that no finite combination of the others implies
the generator for $a$. Generating a filter from a subfamily therefore
encodes the subfamily injectively.

Use the even and odd rows of the
[filter construction](REGULAR_PRESENTATIONS.md#counting-abstract-isomorphism-types)
to make every resulting filter proper, containing all cofinite sets
and without a countable basis. Membership in the filter formed with
all generators still has a finite witness among the generators.
Thus each reported visibility needs only finitely many of them.
One query needs at most countably many, even including its binary
version.

Fix the family using **all** the generators. For any list of
$\kappa<\mathfrak c$ queries, fewer than $\mathfrak c$ generators
suffice to preserve every answer. This uses
$\kappa\cdot\aleph_0<\mathfrak c$, with no regularity assumption on
the continuum. Keeping those and varying the rest gives
$2^{\mathfrak c}$ distinct regular families strictly inside the
coin opens with the same fair prices. They can be chosen pairwise
nonisomorphic. Any abstract isomorphism transports the families by
an order symmetry of $L$, and there are at most $\mathfrak c$ such
symmetries.

## Even on the answer path of the original coin

There is a **fixed list of $\mathfrak c$ strict enlargements** of
the original open family. Each is an image of it by a fair-price
preserving symmetry, so every candidate is countably based, regular
and measured-isomorphic to the original. For each law $p$ at most
countably many of these enlargements change either reply.

To see this, start with the cofinite filter $F_0$. For each branch $a$
of the binary tree, adjoin the complement of its path to the filter.
The paths are infinite and distinct paths have finite intersection.
These are distinct strict refinements of $F_0$, still countably
generated. If a basis element acquires visibility at two different
branches, take the union of the witnessing row sets. This is cofinite,
and the union mask has finite cost by subadditivity. Thus visibility
was already present for $F_0$. There is at most one exceptional
branch per basic element, hence countably many per law. Transport
the comparison back to the original coin by the measured
classification of countably based regular logics.

It follows that any list of fewer than continuum many queries leaves
continuum many alternatives even **to the original family itself**.
The same conclusion applies if the questioner is promised a copy
of the original measured logic.

## Proof status

The list bounds and construction of indistinguishable presentations
are checked in Lean. For deterministic adaptive questioning the same
lower bounds follow on paper. Run the strategy on the indicated fixed
family and collect its actual list of queries. Any alternative with
the same answers on that list follows exactly the same path, by
induction, including at limit stages for transfinite strategies.
This argument concerns exact identification and makes no assertion
about randomized error bounds.

* [ProbeClass](../LocaleLean/Integration/ProbeClass.lean) and
  [QuestionCount](../LocaleLean/Integration/QuestionCount.lean) give
  `questions_suffice`, `query_lower`, `question_count` and `family_count`.
* [RowAgreement](../LocaleLean/Integration/RowAgreement.lean),
  [IndependentRows](../LocaleLean/Integration/IndependentRows.lean)
  and [RowSupport](../LocaleLean/Integration/RowSupport.lean) give
  `Agree.transfer`, `support`, `small_union` and `agreement_many`.
* [LimitQuestions](../LocaleLean/Integration/LimitQuestions.lean)
  and [LimitTypes](../LocaleLean/Integration/LimitTypes.lean) give
  `same_responses` and `distinct_subfamily`.
* [BranchFilters](../LocaleLean/Integration/BranchFilters.lean),
  [BranchAgreement](../LocaleLean/Integration/BranchAgreement.lean)
  and [CoinQuestions](../LocaleLean/Integration/CoinQuestions.lean)
  give `at_most_one`, `change_price`, `strictly_larger`, `countable_exceptions`
  and `many_enlargements`.
* [ProbabilityQuestions](../LocaleLean/Integration/ProbabilityQuestions.lean)
  gives `probability_lower`, `pair_lower` and `probability_count`.
