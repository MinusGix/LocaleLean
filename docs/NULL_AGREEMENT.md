# Recovering the observations from agreement about zeros

Suppose the region lattice $L$ is known, for example from the
[null-piece order](NULL_RECONSTRUCTION.md). A choice of observable
family $S\subseteq L$ gives an equivalence relation on the
σ-valuations **on $L$**,

$$
 p\sim_S q \iff
 \forall U\in S,\quad p(U)=0\ \Longleftrightarrow\ q(U)=0 .
$$

Supply the partition into equivalence classes, keeping the laws as
functions on $L$. **The partition determines $S$ exactly.** No name
for an open, no numerical price on an open and no topology on the
space of laws is needed. The partition is additional data. The
unmarked lattice has [many presentations](ALL_LOGICS.md).

## An exact theorem on any coframe

Let $S$ now be any subset of any coframe. Say agreement on $S$
determines nullity at $A$ if $p\sim_S q$ forces
$p(A)=0\iff q(A)=0$ for all σ-valuations $p,q$. Then

$$
 \text{nullity at }A\text{ is determined}
 \iff A=\bigvee T\quad\text{for some countable }T\subseteq S .
$$

The empty join is included. It suffices to test **zero–infinity**
laws. Their zero sets are exactly the lower sets closed under
countable joins, including the empty join. A join lies in such a set
iff each term does, which proves countable continuity and modularity
of the law zero there and infinite elsewhere. Each such law preserves
filtered meets when a member has finite price.

For the reverse implication of the display use that any σ-valuation
vanishes on a countable join iff it vanishes on every term. For the
forward implication compare two laws.

* $p_A$ vanishes exactly on $\downarrow A$.
* $q_A$ vanishes exactly on the lower closure of countable joins of
  members of $S$ below $A$.

The laws agree on $S$. Agreement at $A$ gives $A\le\bigvee T\le A$
for a countable $T$ of the indicated kind. Neither argument distributes
an intersection over an unbounded join.

For $L=\mathcal S(X)$ the opens form a countably join-closed family
in $L$. Thus a region is observable iff its nullity is determined.
It is also observable iff **equality of prices** on the observables
forces equality of its price, since the two separating laws just
constructed are binary. Even with the filtered condition they still
separate. More generally for countably join-closed $S,T$,

$$
 S\subseteq T\quad\Longleftrightarrow\quad
 \sim_T\ \text{refines}\ \sim_S .
$$

In contrast, on the coin lattice every two finite region laws equal
on the observables are already equal everywhere, in every presentation.
That equality partition therefore carries no information about which
family was chosen. Agreement on **zeros** of probabilities does.

## What changes with only principal zero sets

Keep only the laws $p_A$ above. Their partition now records equality
of $S\cap\downarrow A$. The least element of the class of $A$ is

$$
 i_S(A)=\bigvee(S\cap\downarrow A).
$$

This recovers the arbitrary-join closure of $S$. If the σ-ideals
of the observable logic are principal then $i_S(A)$ is observable,
so these probes suffice. This applies in particular to countably
based logics and to logics carrying a faithful finite law.

There is a strict counterexample in the absence of the condition.
Take the [almost-open modification of the coin](NULL_COUNTEREXAMPLE.md).
Every singleton is open there. Each closed region is a join of the
singletons in the corresponding complement. Some closed region is
not open, since a noncomplemented observable survives in the random
quotient. Split the logic along that complemented open–closed pair,
using the two quotient logics side by side. The resulting fitted
presentation has the **same** region lattice and preserves all finite
outer prices. Its opens strictly enlarge the old family. Both sides
of the split were joins of old opens, so the principal partition
is unchanged. The full zero partition changes.

## Using only probabilities

Here assume $L$ has **some fitted presentation with a faithful
finite law**, and write $b$ for the resulting outer price on $L$.
We can work with a different observable family $S$ on this same
lattice, even a nonfitted one with no countable basis. The presenting
logic has a faithful finite law by transport, so the largest
observable below any region exists. In these hypotheses rarity is
exactly $b$-nullity. All probabilities on $L$ vanish on rare regions.

For $A\ne1$ define the outside probability

$$
 p^A(C)=\frac{b(A\vee C)-b(A)}{b(1)-b(A)}.
$$

The denominator is positive since the least full-price region of
$b$ is top. The increment is a finite σ-valuation. For complemented
$C$ we have $p^A(C)=0$ exactly when $C\le A$. In fact adding $C$ at
zero cost implies $b(A\wedge C)=b(C)$ by modularity. Adding the
complement of $C$ then gives $b(A\vee C')=b(1)$, so $C\le A$.
For complemented $A$ this law is just conditioning on $A'$.

Given a region law $p$, let $U$ be its largest observable zero.
It exists because the zero opens form a σ-ideal. Let $K$ be the
probabilities agreeing with $p$ about the observable zeros. Then

$$
 \forall q\in K,\ q(A)=0
 \quad\Longleftrightarrow\quad
 A\le U\vee N\quad\text{for some rare }N.
$$

If $U\ne1$, the class contains $p^U$. Apply it to $A$ and let
$N=A\wedge U'$. Conversely every member vanishes on $U$ and on all
rare regions. When $U=1$ the probability class is empty and the
formula still holds.

For complemented $A$ the right side simplifies to $A\le U$.
Consequently the join of all complemented common zeros of a
probability class recovers its largest observable zero. Every proper
observable $U$ occurs, by taking $p^U$. Adjoin top to obtain all
of $S$. This algorithm uses only the labeled probability partition
and the order of $L$.

### Precisely what a nullity query detects

Agreement on observable zeros among probabilities determines
nullity at $A$ iff

$$
 A=U\vee N\quad(U\in S,\ N\text{ rare})
 \quad\Longleftrightarrow\quad b(i_S(A))=b(A).
$$

For necessity use the class of $p^A$, whose largest observable zero
is $i_S(A)$. This law vanishes on $A$, so every member must vanish
there. The common-zero formula gives the desired description by
intersecting the rare term with $A$. Sufficiency follows from
vanishing on all rare regions. Taking $A\wedge i_S(A)'$ gives the
numerical criterion. Top is immediate.

Every observable is complemented in $L$. Among complemented regions
the test therefore gives **exact** recognition. Two smaller forms of
the input suffice as well, for complemented $A<1$.

* Given the class of $p^A$, check whether every member vanishes on $A$.
* Given pairwise yes/no answers, check that $p^A$ disagrees on
  observable zeros with $p^B$ for every complemented $B<A$.

For the second test an observable $A$ distinguishes the two laws
itself. If it is absent, $B=i_S(A)$ gives the same zero pattern.
Consequently inclusion of families is equivalent to refinement even
on these pairs. On the coin lattice the
[exact number of queries](AGREEMENT_COUNTS.md) is the continuum.

For a version which erases the region labels from the probabilities
as well, see [reconstruction from fair mixtures](MIXTURE_RECONSTRUCTION.md).

## Lean references

* [BinaryPrices](../LocaleLean/Integration/BinaryPrices.lean),
  [NullAgreement](../LocaleLean/Integration/NullAgreement.lean) and
  [OpenAgreement](../LocaleLean/Integration/OpenAgreement.lean) give
  `determinesNull_iff`, `determinesBinary_iff`, `finer_iff`,
  `observable_iff_null`, `observable_iff_prices` and `observable_iff_filtered`.
* [PrincipalAgreement](../LocaleLean/Integration/PrincipalAgreement.lean),
  [SplitObservations](../LocaleLean/Integration/SplitObservations.lean)
  and [PrincipalAmbiguity](../LocaleLean/Integration/PrincipalAmbiguity.lean)
  give `least_principal`, `observable_iff_principal`, `principal_iff_same`
  and `different_logics`.
* [OutsideProbability](../LocaleLean/Integration/OutsideProbability.lean),
  [ProbabilityModel](../LocaleLean/Integration/ProbabilityModel.lean),
  [ProbabilityClasses](../LocaleLean/Integration/ProbabilityClasses.lean)
  and [ProbabilityDetection](../LocaleLean/Integration/ProbabilityDetection.lean)
  give `offRegion_complemented`, `determines_finite`, `common_zero_iff`,
  `commonPart_eq`, `all_proper_opens`, `probability_iff_price` and
  `observable_one_class`.
* [ProbabilityQuestions](../LocaleLean/Integration/ProbabilityQuestions.lean)
  gives `observable_pair` and `subset_iff_pairs`.
