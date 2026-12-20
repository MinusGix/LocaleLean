# How to put back a missing atom

**The Boolean zeros of one extreme probability reconstruct the entire
σ-sublocale lattice and that probability's Boolean price.** The original
observable opens require separate analysis. There is no basis hypothesis,
no fittedness hypothesis and no requirement that the price extend to a
valuation on regions.

The ordinary zeros give the very same input on fitted logics. In general
they recover the upper interval above the generalized closed hull of
the point. [Free ultrafilters](FILTER_LOGICS.md) show how much can be
lost even for one point.

## The construction on a bare order

For a partial order $P$ let $\mathcal B(P)$ be the lower families
closed under every existing join, including the empty join. A principal
ideal is exactly one having a greatest member. Form the following
suborder with coordinatewise comparison.

$$
   P^+=\{(I,b)\in\mathcal B(P)\times\{0,1\}
          \mid b=0\Rightarrow I\text{ principal}\}.
$$

For every ideal take an upper copy. For every principal ideal also take
a lower copy. Old pieces $p$ are $(\downarrow p,0)$ and the extra point
is $(\bot,1)$. These descriptions use no ambient labels.

Let $L$ be a coframe in which each element is a meet of complemented
elements. In particular this works for the σ-sublocales of any σ-frame.
Let $r$ be an atom and let $P=\{A\in L\mid r\not\le A\}$. Write $T(A)$
for the ideal of pieces below $A$ and $k(I)=\bigvee_L I$ for realization.

Then
$$
   A\longmapsto (T(A),[r\le A]) \qquad L\simeq P^+.
$$
The inverse takes a lower copy to its greatest member and an upper copy
to $k(I)\vee r$. Every isomorphism between two such input orders extends
**uniquely** to the whole lattices. Preservation of the missing atom
follows because it is the only atom outside the old pieces.

The plain trace always identifies the atom with bottom. Moreover
$\bigvee P=1$ iff $r$ is uncomplemented, equivalently iff $P$ has no
greatest member. In that case even a join of zeros equal to top fails
to guarantee trace separation. The two-copy construction still works.

Lean proofs are in [RestoreAtom](../LocaleLean/Integration/RestoreAtom.lean)
and [RestoreSymmetries](../LocaleLean/Integration/RestoreSymmetries.lean),
`restoreAtom`, `covers_iff_no_complement` and `unique_lift`.

## Why the trace part is surjective

In fact take **any** region $R$ and $P=\{A\mid A\wedge R=0\}$.
For an atom $R=r$ this agrees with the previous definition.
There are three facts.

1. $T$ preserves all meets and finite joins. For the join, a piece
   $p\le A\vee B$ is the bounded join of $p\wedge A$ and $p\wedge B$.
2. $A=k(T(A))\vee(A\wedge R)$. An inequality can be checked on $R$
   and on every complemented piece disjoint from $R$. Indeed, if
   $A\not\le B$, cut $A$ by the complement of a complemented superset
   of $B$ witnessing failure. The resulting nonempty part misses $B$.
   If it also misses $R$, a further complemented cut disjoint from $R$
   still leaves a nonempty part. Apply this to the proposed right side.
3. $T(k(I))=I$. Given $p\in P$ below $k(I)$, let $q$ be the join of
   members of $I$ below $p$. It belongs to $I$ by bounded closure.
   On each complemented $K\in P$, intersection with $K$ commutes with
   the join defining $k(I)$. The resulting join is **bounded by $K$**
   and lies in $I$. Thus $p\wedge K\le q$. Also $p\wedge R=0$.
   The same inequality test gives $p\le q$.

Hence $\mathcal B(P)$ recovers $[R,1]$ with inverse
$I\mapsto k(I)\vee R$. The full coframe is

$$
 \{(I,Y)\in\mathcal B(P)\times[0,R]\mid \delta(I)\le Y\},
 \qquad \delta(I)= k(I)\wedge R.
$$

The inverse is $k(I)\vee Y$. The map $\delta$ preserves finite joins.
It vanishes exactly on principal ideals, since bounded closure captures
$k(I)$ whenever that join is still in $P$. When $R$ is an atom this
determines $\delta$ completely. For larger $R$ the additional information
may be essential. See [several missing atoms](MISSING_ATOMS.md).

More generally take **any lower family** $P$, and take $R$ above the
meet of the complements of the complemented members of $P$. The same
two coordinates work, with the extra inequality $T(Y)\le I$. To check
sufficiency, the preceding argument for $T(k(I))\le I$ needs only
$T(k(I)\wedge R)\le I$. This follows from the two inequalities. The
inverse $k(I)\vee Y$ then has the requested coordinates by finite
distributivity and preservation of binary joins by $T$.

See [RelativeRecovery](../LocaleLean/Integration/RelativeRecovery.lean),
`trace_coframe`, `check_ideal`, `pair_iff` and `relative`, and
[PuncturedRegions](../LocaleLean/Integration/PuncturedRegions.lean),
`upper`, `acquired_bot`, `acquired_sup` and `glued`. These order
arguments require no countable selection.

## Probability and extension

An [extreme probability](POINT_RECOVERY.md) is the Dirac law at a
σ-frame point $x$. Its region atom is $r_x$. The Boolean price of $A$
is exactly $[r_x\le A]$. Thus the second coordinate in $P^+$ is already
the full price function. Two intrinsic tests on $P$ give different
information.

| Order property | Meaning |
|---|---|
| A greatest piece exists | The point atom is complemented. |
| Every sequence of pieces has an upper bound in $P$ | The point detects countable joins, equivalently its Boolean price is a valuation on regions. |

Indeed a countable join misses the point precisely when the sequence
is bounded by some region missing it. For a point, detection of such
joins is equivalent to existence of a cocontinuous extension. Under
[countable selection on complemented regions](COUNTABLE_EXTENSION.md)
the second test decides existence of **any** extension and guarantees
uniqueness. Outside that hypothesis another extension can exist even
when the test fails.

See [PointZeros](../LocaleLean/Integration/PointZeros.lean),
`recoverZeros`, `recover_price`, `unique_extension`, and
[PointBounded](../LocaleLean/Integration/PointBounded.lean), `bounded_iff`,
`greatest_iff` and `unique_iff_bounded`.

## Ordinary price and the exact separation condition

For any σ-ideal $J$ of opens, put $R_J=\bigwedge_{u\in J} F_u$, where
$F_u$ is the closed complement of the open region $O_u$. Then

$$
   A\wedge R_J=0 \quad\Longleftrightarrow\quad
   \exists u\in J,\ A\le O_u.
$$

For the forward direction the family consisting of $A$ and all the
$F_u$ has empty meet. The Lindelöf property of the congruence frame
reduces this to countably many. Take their corresponding join of
opens in $J$. In particular the order of regions contained in a single
null open for **any** law recovers the interval above $R_J$ for its
zero ideal $J$. Also $R_J$ is complemented iff $J$ is principal.

For a point law every ordinary zero has a zero open envelope since
open prices are zero or one. Here $J$ is the kernel σ-ideal of the
point, so $R_J$ is the generalized closed hull of $x$. The following
are equivalent.

* The ordinary and Boolean zeros coincide as families of regions.
* $R_J=r_x$.
* For each $u$ true at $x$ there is a $v$ false at $x$ with $u\vee v=1$.

For the first equivalence the set of pieces disjoint from a region
determines it by complemented separation. For the second, test the
closed complement of each such $u$ in the displayed formula. Conversely
the condition identifies every true open with top on $R_J$ and every
false open with bottom. Fittedness implies this condition since it
allows the point to be separated from $F_u$ by an open. The test
concerns equality of the two zero families, not an accidental abstract
isomorphism between orders.

[IdealAvoidance](../LocaleLean/Integration/IdealAvoidance.lean) and
[ClosedPoints](../LocaleLean/Integration/ClosedPoints.lean) prove
`avoids_generalized`, `complemented_iff_principal`, `ordinaryUpper`,
`same_zeros`, `closure_test` and `restoreClosed`.
