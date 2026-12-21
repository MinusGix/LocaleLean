# Reconstructing sublocales from probability zero

**The bounded-join conjecture holds.** Let $L$ be the lattice of
σ-sublocales of the random fair-coin locale, and give the set $P$ of
its null sublocales only its order. Form the following poset, ordered
by inclusion.

$$
\mathcal B(P)=\{I\subseteq P\mid I\text{ is lower and contains every
join in }P\text{ of a subset of }I\}.
$$

Include the empty join. A subset of $P$ has a join in $P$ exactly when
it has an upper bound in $P$. The bound need not belong to $I$.
The test uses only order comparisons in $P$. In particular, checking
that $p$ is a least upper bound requires no ambient joins.

The [Lean order isomorphism](../LocaleLean/Integration/NullReconstruction.lean)
and its inverse are

$$
L \simeq \mathcal B(P),\qquad
 A\longmapsto \{p\in P\mid p\le A\},\qquad
 I\longmapsto \bigvee_L I.
$$

Null pieces correspond to principal ideals. The top is $P$ itself.
Meets are intersections. A join is the least member of $\mathcal B(P)$
containing the union, obtained by intersecting all such members.
Thus the order reconstructs all lattice operations, even for
families with no common null bound.

| Structure | What the null order determines on the random coin locale |
|---|---|
| Sublocales | The full lattice, with the original null pieces marked |
| Symmetries | Every null-order automorphism extends uniquely to this lattice |
| Exact exceptions | A direct countability test inside the null poset recognizes null $G_\delta$ regions |
| Laws | All finite laws have an intrinsic description on the lattice |
| Observable opens | Even specifying every outer mass leaves a symmetry that moves a clopen outside the opens |

The main theorems below have Lean proofs. For the subsequent
classification, extension criteria, ordinary stream models and
counterexamples see the [research guide](RECONSTRUCTION_GUIDE.md).
No claim of historical priority is intended.

## Why the proposed proof works

For an open $u$, write $F_u$ for its closed complement and $C_u$ for
the smallest dense sublocale of $F_u$. In congruence notation this is
Manuell's clear congruence for the principal ideal below $u$.

$$
a\equiv_{C_u} b\quad\Longleftrightarrow\quad
\forall x,\ (a\wedge x\le u\ \Longleftrightarrow\ b\wedge x\le u).
$$

The key calculation is

$$
C_u\le Y\quad\Longleftrightarrow\quad
\forall a,\ u\equiv_Y u\vee a\ \Longrightarrow\ a\le u.
\tag{1}
$$

For the forward direction test the defining relation at $x=\top$.
Conversely, if $a\equiv_Y b$ and $a\wedge x\le u$, join the restricted
equality with $u$. Equation (1) forces $b\wedge x\le u$. Exchange $a,b$
for the other direction. Geometrically (1) tests whether $Y\wedge F_u$
is dense in $F_u$.

### The countable selection

Let $b_i$ be a countable basis, meaning that to prove $a\le u$ it
suffices to prove $b_i\le u$ for every $b_i\le a$. Suppose
$C_u\le\bigvee S$. For each $i$ with $b_i\nleq u$, choose $Y_i\in S$
on which $u$ and $u\vee b_i$ differ. Such a witness exists by (1),
since the congruence of a join is the intersection of the congruences.
The chosen family still covers $C_u$. Indeed, equality of $u$ and
$u\vee a$ on the chosen family implies equality of $u$ and $u\vee b_i$
there for every $b_i\le a$, by meeting with $u\vee b_i$. Hence $a\le u$.

This gives a countable subcover of **one clear piece** by members of
the original family. It makes no assertion that an arbitrary null piece
admits such a subcover. In particular it never requires
$N\wedge\bigvee S=\bigvee_{Y\in S}(N\wedge Y)$, which
[can fail even for countable covers](PROBABILITY_ZERO.md#a-closed-cover-that-misses-a-dense-region).

### How to handle the closed hull

The union of all opens that vanish on a remainder $T$ needs
justification in a σ-frame. More generally every $Y$-class of an open
$a$ has a largest representative $u$. Take the countable join whose
$i$th term is $a\vee b_i$ if this is equivalent to $a$, and $a$ otherwise.
The result is equivalent to $a$. If $a\equiv_Y a\vee x$, every basic
open below $x$ lies below $u$, so $x\le u$.

For $a=\bot$ and $Y=T$ this gives the largest vanishing open $u$.
Thus the generalized closure of $T$ is the actual closed sublocale
$F_u$. Its complement is available, $C_u\le T$ by (1), and $C_u$
is nonempty whenever $T$ is. One cannot assume that an arbitrary
σ-ideal of opens is principal on an unbased σ-frame.

In the proposed proof let $N\le\bigvee I$ be null and let $M$ be the
join of members of $I$ below $N$. Then $M\in I$. If $N\nleq M$,
fittedness gives an open containing $M$ whose closed complement cuts
out a nonempty remainder $T$ in $N$. Select countably many members
of $I$ covering $C_u$ as above. Their join is null, so belongs to $I$.
Lower closure puts $C_u$ in $I$, hence below $M$, contradicting
$C_u\le T$ and $T\wedge M=\bot$.

### Removing fittedness from the reconstruction step

The [checked proof](../LocaleLean/Congruence/CountableCover.lean)
uses greatest representatives for *all* classes. If every $C_u$ below
$Y$ lies below $Z$, take $a\equiv_Z b$ and the greatest representative
$u$ of $a$ modulo $Y$. Equation (1) puts $C_u$ below $Y$, hence below
$Z$. Then $b\le u$, so $a\equiv_Y a\vee b$. Interchanging $a,b$ gives
$a\equiv_Y b$. Thus $Y\le Z$.

Consequently the $C_u$ generate the lattice by joins. Lean also proves
that an element admits countable subcovers by arbitrary sublocales iff
it is a countable join of these principal clear pieces. This statement
uses the **sublocale order**. The Lindelöf theorem for the dual frame
of congruences concerns the opposite order.

## The order theorem and its universal property

[Reconstruction.lean](../LocaleLean/SigmaSublocale/Reconstruction.lean)
works for any complete lattice generated by elements admitting countable
subcovers. Let $P$ be lower and closed under countable ambient joins,
including bottom. Write $D=\bigvee P$. Then

$$
[\bot,D]\simeq \mathcal B(P).
$$

To see surjectivity take $I\in\mathcal B(P)$ and $p\in P$ with
$p\le\bigvee I$. For each generator $k\le p$ choose countably many
members of $I$ covering $k$. Their join belongs to $P$, hence to $I$.
Thus $k\in I$. Now take the join of all members of $I$ below $p$.
It is bounded by $p$ and dominates every generator below $p$, hence is
$p$. This last join is where arbitrary bounded-join closure enters.
Conversely each generator below $D$ lies in $P$ by countable selection,
giving injectivity on the interval. No distributivity assumption enters
the order theorem.

When $D=\top$, a monotone map $f:P\to M$ into a complete lattice
extends uniquely to an arbitrary-join homomorphism iff it preserves
every join existing in $P$. Its value at $A$ is
$\bigvee_{p\le A} f(p)$. For each $m$, the set of pieces with
$f(p)\le m$ belongs to $\mathcal B(P)$ and defines the right adjoint.
See **Order.BoundedJoinIdeal.extends_iff**. This property alone
imposes no preservation of meets or observability.

## Mixed spaces and positive atoms

[NullAtoms.lean](../LocaleLean/Integration/NullAtoms.lean) proves for a
**finite σ-valuation on a countably based fitted σ-frame**

$$
 A\le\bigvee P
 \quad\Longleftrightarrow\quad
 \text{every minimal nonempty sublocale below }A\text{ is null}.
$$

These atoms are lattice atoms of sublocales. The statement makes no
identification with atoms in a measure algebra. No faithfulness,
clopen basis, filtration or spatial presentation is required.

* Each atom equals a nonempty clear generator below it. If covered by
  nulls it has a countable null subcover, hence is null.
* Suppose $A$ contains no positive atom. Every nonempty $B\le A$ meets
  arbitrarily cheap ambient opens. Otherwise every nonempty part of $B$
  costs at least some $r>0$. Each must split into two disjoint nonempty
  parts. Indeed, separate a proper nonempty part by fittedness and take
  the remainder in the closed complement. Modularity then forces mass
  at least $nr$ for every $n$, contradicting finiteness.
* For $C_u\le A$, spend summable budgets meeting its nonzero basic
  restrictions. Their open union contains $C_u$ by (1). The total budget
  can be arbitrarily small, so $C_u$ is null. Join generation finishes.

The [arbitrary-law extension of the atom criterion](NULL_CRITERION.md#arbitrary-laws-on-countably-based-fitted-spaces)
retains the condition on atoms and requires that $A$ lie under a
countable union of finite-price opens. For $A=1$ this extra condition
is σ-finiteness. In particular the displayed atom criterion also holds
for every σ-finite law.

For any valuation without fittedness the [interval isomorphism
and exact clear-piece test](../LocaleLean/Integration/NullReconstruction.lean)
still hold under the basis hypothesis. Full recovery by traces is then
equivalent to nullity of every $C_u$. Outside the interval, $A$ and
$A\wedge D$ have identical traces.

## Exactly isolable exceptions

On any fitted σ-frame and for **any** σ-valuation, a null $Z$ is
$G_\delta$ iff the following condition holds entirely in $P$.

> For every nonempty family $S$ of null pieces, if all common lower
> bounds of $S$ lie below $Z$, some nonempty countable subfamily
> already has that property.

The [proof](../LocaleLean/Integration/IntrinsicGDelta.lean) uses
Lindelöfness in the dual order. Open sublocales are complemented,
hence Lindelöf elements there, as are their countable meets in the
sublocale order. Conversely take a null $G_\delta$ envelope $G$ of $Z$
from the infinite-locus theorem. Intersect $G$ with every open
neighborhood of $Z$. Their common meet is $Z$ by fittedness. Select
countably many by the stated condition and combine with the tests for
$G$. Nonemptiness avoids assuming a top in $P$.

Thus every null symmetry preserves the [exact exception classes](EXACT_EXCEPTIONS.md)
on random coins. It also preserves the property of having no nonempty
exactly isolable part. Conversely, the
[order of the exact exceptions alone](EXACT_RECONSTRUCTION.md)
recovers all nulls by taking countably complete filters, and then
all regions by bounded-join completion.

## Laws survive, observable opens can move

[Finite laws](../LocaleLean/Measure/SublocaleLaws.lean) on any fitted
base correspond bijectively to finite **cocontinuous σ-valuations**
on its sublocale lattice. Cocontinuity means that the value of any
nonempty filtered meet is the infimum of the values. Simpson's theorem
supplies the forward map $\nu\mapsto\nu^*$. Restriction to opens
gives the inverse because the open neighborhoods of each region form
a filtered family with that region as meet. Total mass is preserved.
Consequently the null order of random coins describes the probability
laws as the mass-one slice.

By the [change-of-law theorem](CHANGE_OF_LAW.md), the marked null
pieces on the faithful random locale are exactly the regions assigned
zero by *every* finite law. Within the reconstructed laws one can
select the measure class by requiring zero set exactly $P$. The
[stream representation](STREAM_SYMMETRIES.md#finite-laws) identifies
all finite laws with ordinary finite Borel measures absolutely continuous
with respect to fair measure. Faithful laws correspond to equivalence
of measures. There are distinct faithful probabilities arbitrarily
close in all outer prices, as in the
[second-law construction](PRICE_RECONSTRUCTION.md#constructing-a-second-law).

There is a stronger ambiguity. The [checked symmetry](../LocaleLean/Integration/NullSymmetry.lean)
uses bitwise reversal $r$ on random coins. For the dense proper open
alarm $E$ from the [rare-block example](SIGNED_GAMES.md), put
$U=E\wedge rE$. This is dense, proper and invariant. Let $F$ be its
closed complement and write $O$ for the open sublocale of $U$. Define

$$
s(A)=(A\wedge O)\vee(rA\wedge F).
$$

Finite distributivity gives $s^2=1$. Modularity across this disjoint
split and invariance of the fair law give $\mu^*(sA)=\mu^*(A)$ for
**every** sublocale. Consequently $s$ is the unique extension of its
restriction to nulls.

Let $H$ be first heads and $T=rH$ first tails. Then
$s(H)\wedge T=F\wedge T$. This is nonempty because otherwise
$T\le O$, hence also $H\le O$ by reversal. Yet $F$ has empty interior.
If $s(H)$ were open the intersection would be open, a contradiction.
Thus even the measured lattice cannot intrinsically designate the
original family of opens. Nevertheless, [two suitable prices](PRICE_RECONSTRUCTION.md)
on complemented regions recover the actual family.

## Limits and next questions

* **Detection can fail without atoms.** The [Boolean coin example](NULL_SELECTION.md#why-atomlessness-ceases-to-suffice)
  is fitted and carries a faithful probability. It has no sublocale
  atoms and only bottom is null. It has countable selection for
  reconstruction of the interval, yet the interval is trivial.
* **Adding a positive atom.** An isolated point with positive mass
  leaves the null order unchanged after mixing the laws. The region
  lattice acquires a two-element factor. In particular the random
  coin lattice has no atoms, whereas the enlarged lattice does. This
  is a paper specialization of the [disjoint sum formulas](../LocaleLean/Integration/DisjointLaws.lean)
  and the [equivalence of atoms and points](../LocaleLean/SigmaSublocale/PointAtoms.lean).
* **Recovery beyond a countable basis.** The [intrinsic test (L)](NULL_CRITERION.md)
  exactly characterizes interval recovery for every fitted law. It
  also works under a [weaker condition on equal-price differences](BEYOND_FITTED.md#the-weaker-condition-for-null-reconstruction).
  Even when every region is generated by nulls, [two spaces](NULL_COUNTEREXAMPLE.md)
  can have the same null order and different full lattices.
* **Which observables?** There are recognition tests for
  [copies of the coin logic](OBSERVABLE_RECOGNITION.md) and for
  [arbitrary logics](ALL_LOGICS.md). Among countably based regular
  presentations the abstract coin logic is determined. Without
  countable bases there are [many different regular logics](REGULAR_PRESENTATIONS.md)
  on the very same measured lattice.

## Literature and proof status

* [Alex Simpson, *Measure, Randomness and Sublocales*](mrs.pdf),
  Definitions 3.3 and 4.3, Propositions 3.4 and 3.13, Theorems 1 and 2,
  and Examples 6.5–6.6. Countable bases imply strong Lindelöfness,
  so the σ-sublocales here agree with ordinary sublocales on the coin
  example. The Lean constructions work directly with σ-congruences.
* [Graham Manuell, *A special class of congruences on κ-frames*](1705.07085v1.pdf),
  Lemma 3.3 and Theorem 3.7 give the clear formula and meet generation
  in congruence order. The [thesis](manuell_congruence_frames.pdf),
  Corollaries 2.52–2.53, establishes the frame and Lindelöf results
  used on the dual side. See also [Madden on κ-frames](kframesm.pdf).
* [Raquel Bernardes, *Measure and integration on σ-sublocales*](p2517.pdf),
  especially Theorem 5.4, gives related context on indefinite integrals
  as measures. The reconstruction uses order and outer mass directly.

The earlier [null generation proof](../LocaleLean/Integration/NullPieces.lean)
provides the fair-coin cover of top. The countable selection,
representation, atom criterion, map extension, intrinsic exception
test, law equivalence and symmetry above are proved in the linked
Lean modules. The proofs use classical reasoning and choice, including
countable selections. The literature comparison is limited to these
sources and does not establish novelty.
