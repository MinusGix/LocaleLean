# Selection below the covering number of the meagre ideal

**For a regular presentation of the random coin lattice of weight
less than $\operatorname{cov}(\mathcal M)$, invariance under any
nonzero power of the shift forces the original family of opens.**
The competing logic need not be given a law. Weight here is the
least size of a σ-frame basis, with joins of at most countably many
basis elements allowed. The proof uses the order description in
[one symmetry](SHIFT_RECONSTRUCTION.md).

The result is checked in Lean. It always covers countable bases.
Whether the inequality permits uncountable ones depends on the set
theory. There is no sharpness claim for this bound. The
[sharp threshold for detection by nulls](DETECTION_THRESHOLD.md)
concerns a different problem.

## A selection principle

Use $\operatorname{cov}(\mathcal M)$ for the least size of a family of
dense open subsets of Baire space $\mathbb N^{\mathbb N}$ with empty
intersection. This is the usual covering number of the meagre ideal.
On paper, complements give a cover by closed nowhere dense sets, and
a cover by meagre sets expands to such a cover with only countably many
terms per member. The Baire theorem excludes countable covers.

Lean works directly with the dense open definition and proves
$$
 \aleph_0 < \operatorname{cov}(\mathcal M)\le \mathfrak r,
$$
where $\mathfrak r$ is the [reaping number](PARTITION_THRESHOLDS.md).
For the second inequality, a single infinite set of integers has an
open dense requirement on a sequence of naturals. Both values 0 and 1
must occur on the set. Meeting all the requirements splits each member
of the family into two nonempty parts. The exact version of reaping
with nonempty parts and the usual version with infinite parts agree
after closing the family under removal of finite initial segments.

Suppose that from each state one can choose among a sequence of next
states. For each of fewer than $\operatorname{cov}(\mathcal M)$
requirements suppose that from **any** state some next state meets it.
Then there is a single countable path visiting all the requirements.
Indeed paths are coded by sequences of naturals. Visiting one requirement
at some finite stage is open, since it depends on a finite initial
segment, and dense, since any initial segment can be extended by one
more step to achieve it. A state may meet many requirements at once.

See [CategoryCover](../LocaleLean/Integration/CategoryCover.lean)
and [CountableChoices](../LocaleLean/Integration/CountableChoices.lean)
(`uncountable`, `le_reaping`, `path` in `CategoryCover`).

## Countable branching in the continuity argument

Use the notation of [simultaneous continuity](LOCAL_CONTINUITY.md).
Here the test algebra $S$ is countable. The open basis may have any
size strictly below $\operatorname{cov}(\mathcal M)$. Suppose there
is no nonempty open patch of continuity inside $u$.

A state consists of a chosen test $A$, a remaining open part $V$
disjoint from $A$, and a strict upper bound $c$ on $p(A)+p(E(V))$.
For a basic open $w$ require that every permitted pair of later
upper bounds $A',Z'$ with $w\nleq Z'$ split $w$ on the complement
of $Z'$. Explicitly,
$$
 w\wedge A'\nleq Z',\qquad w\nleq A'\vee Z'.
$$
A permitted pair dominates $A,E(V)$ respectively and has total price
at most the bound. The crossing argument attains this requirement
from any state by one step, with two useful extra properties.

* The next chosen test $B$ determines the next remaining part. It is
  $V\wedge E(B)$. This also holds for a step that leaves $A,V$ unchanged.
* The next bound can be reduced to a rational number in the strict gap.
  Reducing it preserves the requirement.

Thus **all** the choices needed at a fixed state are covered by a
countable list, encoded by $(B,q)\in S\times\mathbb Q$. Apply the
selection principle. At the limit take the price-preserving upper
bounds as in the countable proof. The nonempty closed remainder
admits no decision on any surviving basic open. This contradicts the
decision property and proves the common patch theorem in this range.

See [CountableStages](../LocaleLean/Integration/CountableStages.lean)
and [CategoryPatches](../LocaleLean/Integration/CategoryPatches.lean)
(`Stage.attend`, `Order.BooleanTopology.category_patch`).

## Why all invariant tests are covered

The order formula for clopens quantifies over potentially uncountable
algebras of questions with predecessors. For any one question take the
closure under Boolean operations and one chosen predecessor for each
member. Finite expressions in these operations and countably many
seeds give a countable subalgebra. The hypothesis on countable joins
is inherited. On the smaller algebra there is a greatest common open
patch and it is nonzero in a nontrivial logic. It is carried into itself
by the action. Open ergodicity makes it the entire space. Apply this
to every question.

More generally let $X,Y$ be regular, with bases below this bound, $X$
fitted with a faithful finite law. Let $a$ be an automorphism of $X$
such that $a(v)\le v$ implies $v=0$ or $v=1$. If an order isomorphism
$\mathcal S(Y)\to\mathcal S(X)$ takes the opens of $Y$ to a family
preserved setwise by the induced action, this family consists of
exactly the opens of $X$. First transfer the law and obtain clopen
generation on $Y$. The test on $X$ gives one inclusion. It transports
the ergodicity condition to $Y$, where the same test gives the reverse
inclusion.

See [CountableQuestions](../LocaleLean/Integration/CountableQuestions.lean),
[CategoryTests](../LocaleLean/Integration/CategoryTests.lean) and
[CategoryRecognition](../LocaleLean/Integration/CategoryRecognition.lean)
(`category_clopens`, `category_opens`, `category_conjugacy`,
`category_presentation` and `Coordinates.unique_below_cover`).
