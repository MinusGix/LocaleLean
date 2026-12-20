# How much is lost by mixing point laws?

For [one point](ONE_POINT_RECONSTRUCTION.md), the order of the Boolean
zeros suffices. **Two equally weighted points already give a negative
answer**, even for Boolean σ-frames where ordinary and Boolean prices
agree, the zeros join to top, and both charged atoms are uncomplemented.
The reason is that the combined zero order can lose the assignment of
the old pieces to the two points.

For finitely many missing points, one ideal per point restores the full
lattice. The ambiguity in these extra ideals is exactly a bounded change.
In an important case the ideals reduce to a partition of a set up to
countable changes. See [the classification and counterexamples](COUNTABLE_PARTITIONS.md).

## Any family of missing atoms

Let $L$ be a coframe with a complemented meet basis. Fix atoms $r_i$,
indexed by a set $E$. Use the following notation.

$$
\begin{aligned}
 P&=\{A\in L\mid\forall i,\ r_i\not\le A\},\\
 T(A)&=\{p\in P\mid p\le A\},\qquad S(A)=\{i\mid r_i\le A\},\\
 k(I)&=\bigvee_L I,\qquad I\in\mathcal B(P).
\end{aligned}
$$

The order $\mathcal B(P)$ consists of the lower families of $P$ closed
under every existing join. For a finite strictly positive mixture of
Dirac laws these are the pieces of Boolean price zero and their
bounded-join ideals. The same description of $P$ holds for a countable
positive mixture. For example
[PointMixtures](../LocaleLean/Integration/PointMixtures.lean) proves it
for geometric weights and [TwoExtremeLaws](../LocaleLean/Integration/TwoExtremeLaws.lean)
for a midpoint. Finite additivity of the Boolean price **in the law**
is sufficient here. No extension in the region variable is required.

The assignment
$$
  A\longmapsto (T(A), S(A))\in\mathcal B(P)\times\mathcal P(E)
$$
is an order embedding preserving arbitrary meets and finite joins.
To test $A\le B$, choose any complemented $V\ge B$. With $W$ its
complement, $A\wedge W$ cannot contain any labeled atom if
$S(A)\subseteq S(B)$. Thus $A\wedge W\in P$. If also
$T(A)\subseteq T(B)$ then it lies below $B$ and is zero. Intersecting
these $V$ gives $A\le B$.

Consequently giving the set of pairs belonging to **complemented
regions** suffices. Take all arbitrary meets of these pairs in the
product. This does not require the family of missing points to be
discrete. The image result is `AtomFamily.read_range` in
[MissingPoints](../LocaleLean/Integration/MissingPoints.lean).

## When one mark per atom is enough

Assume that every $S\subseteq E$ occurs on a region containing no
nonzero old piece, i.e. with $T(A)=\bot$. This is `Independent` in
[SeparateAtoms](../LocaleLean/Integration/SeparateAtoms.lean).
It means precisely that one can add any selection of missing atoms
without thereby adding other points or a nonzero old piece. In
particular the labels are distinct.

* **Finite** sets of distinct atoms satisfy this by finite
  distributivity. Each individual atom has bottom trace and finite
  joins preserve the two coordinates.
* For **countably many** distinct points of a fitted σ-frame, this
  holds iff every nonempty part of their join contains a point.
  Their join cannot acquire a further point $y$. For each of the chosen
  points find an open containing it and missing $y$, then take a
  countable join. A nonempty pointless region in the join would be an
  old piece. These statements are proved by `join_points` and
  `independent_iff` in
  [CountablePointClosure](../LocaleLean/Integration/CountablePointClosure.lean).
* On a Boolean σ-frame all countable sets of distinct points qualify.
  Any region missing those points lies in one open missing all of them.
  Its closed complement contains their join. See
  [CountableBooleanPoints](../LocaleLean/Integration/CountableBooleanPoints.lean).

Under this hypothesis, choose a complemented $V_i$ containing $r_i$
and no other labeled atom. To obtain one, realize the set of all
other labels and choose the complement of a complemented superset
missing $r_i$. Record just
$$
             J_i=T(V_i).
$$
These are complemented elements of $\mathcal B(P)$ because $T$ preserves
both finite lattice operations and bounds. The full lattice is

$$
 \boxed{\quad
 \{(I,S)\mid I\in\mathcal B(P),\ S\subseteq E,\
          i\notin S\ \Longrightarrow\ I\cap J_i
             \text{ has a greatest member}\}.\quad}
$$

Here is a proof. Choose $R$ with all labels and bottom trace.
An element is in $P$ iff it is disjoint from $R$. Therefore
$T(k(I))=I$ by [relative reconstruction](ONE_POINT_RECONSTRUCTION.md#why-the-trace-part-is-surjective).
As $V_i$ is complemented,
$$
      k(I)\wedge V_i=k(I\cap J_i).
$$
The right side is in $P$ exactly when $I\cap J_i$ is principal. The
left side is in $P$ precisely when $r_i\not\le k(I)$. Thus this is the
full list of **forced** points. To realize a permitted pair, join
$k(I)$ with a region having coordinates $(\bot,S)$. This is a finite
join, so it produces the specified pair.

See [PointMarks](../LocaleLean/Integration/PointMarks.lean), `imposed`,
`pair` and `restore`. For one label take $V_1=1$. The mark is then
always the largest ideal. This recovers the one-point rule.

## The exact equivalence on the marks

For two ideals write $J\sim K$ when there are $p,q\in P$ with
$$
  J\le K\vee\downarrow p,\qquad K\le J\vee\downarrow q.
$$
The joins here are joins of ideals. For complemented $J,K$ this is
equivalent to
$$
  \forall I\in\mathcal B(P),\quad I\cap J\text{ principal}
       \ \Longleftrightarrow\ I\cap K\text{ principal}.
$$

In one direction intersect the bounds with $I$. Finite distributivity
in $\mathcal B(P)$ follows from the surjective trace. Being bounded by
a finite join of principal ideals is enough, since $P$ is closed under
finite joins and a bounded ideal is principal. For the reverse take
$I$ to be each of the complements of $J,K$ in turn.

Now give an isomorphism of old orders and a bijection of missing
points. There is a unique isomorphism of full lattices extending both
**iff** the induced transport of ideals matches each $J_i$ up to
$\sim$. Indeed realization is preserved by every such extension, so
the forced labels must match. Conversely the displayed description
of the pairs lets the two isomorphisms act coordinatewise. It also
proves uniqueness. Without a prescribed bijection, any extension must
permute the missing atoms, since these are exactly the atoms outside
the old family.

[IdealLabels](../LocaleLean/Integration/IdealLabels.lean) proves
`modBound_iff` and `same_labels`.
[LabelSymmetries](../LocaleLean/Integration/LabelSymmetries.lean)
proves `matches_iff` and `extension_iff` with the two families indexed
by the same set after relabeling.
