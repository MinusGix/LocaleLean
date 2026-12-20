# When observable prices do and do not determine an extension

The [Boolean extension theorem](BOOLEAN_EXTENSION.md) separates
existence of an extension from uniqueness and preservation of
filtered meets. These examples show how much data can be kept fixed.

| Fixed data | What can still vary |
|---|---|
| A countably based logic, its ordinary outer nulls and every open price except one | Whether any extension exists |
| A Boolean logic, every open price and every zero region of the extension | Whether the extension is cocontinuous |
| A point and its Dirac law on a larger logic | Two extensions can have no common probability upper bound |

The constructions, comparisons and existence claims are proved in Lean.
The cardinal interpretation of the tree codes in the second example
is a paper observation.

## Moving one price on a chain

First a general fact. For any point $p$ of a countably based σ-frame
$X$, the Dirac law at $p$ extends to $\mathcal S(X)$ **iff** the atom
$P=\ker p$ is complemented. When it exists, the extension is unique
and cocontinuous.

Indeed $P$ is a countable meet of constructibles. Take the closed
complement of the greatest false open at $p$ and intersect with all
true basic opens. The greatest false open exists by countable
generation of joins. These conditions decide every open at $p$.
By [agreement on countable meets](BOOLEAN_EXTENSION.md#one-region-detects-the-largest-error)
any extension prices $P$ at one.

More generally, every atom charged by **any finite region law** is
complemented when $X$ has a countable basis. Write the atom as
$\bigwedge_n C_n$ as above. Its join with $\bigvee_n C_n^c$ is top,
and the two prices sum to the total by the finite partial join argument.
Their intersection therefore has price zero. It lies below the positive
atom and must be bottom. Conversely, a complemented atom detects even
arbitrary joins and its membership indicator is a σ-valuation.
See [PointExtension.lean](../LocaleLean/Integration/PointExtension.lean)
and [AtomicProbability.lean](../LocaleLean/Integration/AtomicProbability.lean).

### A single ambiguous cut

Take $X$ to be the lower sets of $\mathbb Q$, with basis
$\downarrow q$. Each rational $q$ gives a point by membership.
Its atom is $O_{\downarrow q}\wedge F_{(-\infty,q)}$, hence
complemented. These atoms join to top since they separate the opens.

There is also a point $p$ testing whether the lower set contains a
**strictly positive** rational. It is distinct from all those points.
Its atom is rare. If joining it to $Z$ gives top, every rational atom
must lie in $Z$ by finite distributivity, so $Z$ is top. Thus $\delta_p$
has no extension.

Let $\alpha$ give mass $2^{-n-1}$ to the $n$th term of a surjective
enumeration of the rationals. This law is faithful and extends by
the weighted sum of membership indicators of their complemented
atoms. Form

$$
 g=(\alpha+\delta_0)/2,\qquad
 s=(\alpha+\delta_p)/2,\qquad
 h=(g+r s)/(1+r),\qquad 0<r<\infty .
$$

Both $g$ and $h$ are faithful probabilities. The first extends.
The second has no extension, since the
[Boolean test](BOOLEAN_EXTENSION.md#where-continuity-can-fail)
for a positive mixture implies the test for each component, and
faithfulness makes that test necessary for any extension.

The two point tests differ on exactly $\downarrow 0$. A lower set
containing zero but no positive rational can only be that one.
Hence $g,h$ agree everywhere else, and for **every region** $A$,

$$\frac{g^*(A)}{1+r}\le h^*(A)\le g^*(A).$$

The outer nulls are identical. One can take $r$ arbitrarily small.
Thus even uniformly close outer prices on all regions do not decide
existence. Increment comparison in the theorem is essential.

The Lean proofs are [RationalRays.lean](../LocaleLean/Integration/RationalRays.lean)
and [RationalPerturbation.lean](../LocaleLean/Integration/RationalPerturbation.lean),
especially `no_extension`, `same_elsewhere`, `changes_price`,
`outer_near` and `same_nulls`.

## One Dirac law on a large Boolean logic

Let $I$ be a set of coordinates, $\Omega=2^I$ and $o$ the all-zero
point. The Boolean σ-frame $X$ consists of **all** subsets of $\Omega$
whose membership depends on countably many coordinates. This imposes
no Borel condition on those coordinates. Our observable law is
$\delta_o$. The logic is fitted.

Lean takes $I=\mathcal P(H)$ with $H$ a type of well-founded countably
branching search trees, carrying natural numbers and binary sequences
as labels. A set is small if contained in the range of a map from
$H$. Small sets include the countable sets and are closed under finite
unions. Cantor's theorem says $I$ is not small. On paper $|H|=\mathfrak c$,
since a tree and its labels can be coded on countably many finite
paths, and one label can already be any binary sequence.

Write $x\in Z$ for $\ker(x)\le Z$ in the region lattice. For each
$D\subseteq I$ put

$$
 \eta_D(Z)=1
 \iff \exists K\text{ small},\quad
       \forall x,\quad x|_{D\cup K}=0\ \Longrightarrow\ x\in Z .
$$

All other values are zero. Each $\eta_D$ is a probability σ-valuation.
They agree on **all opens**, since the support of an open can be put
into $K$ and the origin always satisfies the zero conditions.

For $E\subseteq I$ let $Z_E$ be the meet of the clopen tests
$x_i=0$ for $i\in E$. By trying a single nonzero bit,

$$
 \eta_D(Z_E)=1\iff E\setminus D\text{ is small},\qquad
 \eta_D\le\eta_E\iff D\setminus E\text{ is small}.
$$

Here the order on extensions is **pointwise on regions**. Thus this
family realizes inclusion modulo small sets. Its greatest member
$\eta_I$ is the indicator of containing the origin atom. It preserves
nonempty filtered meets. By uniqueness of cocontinuous extensions,
$\eta_D$ is cocontinuous iff $I\setminus D$ is small. Exactly then
it gives the origin atom price one. In particular $\eta_\varnothing$
and $\eta_I$ disagree even on that atom.

### Why countable joins work

Fix $D$. If $x$ misses a region, there is an event true at $x$ that
the region kills. Use the Boolean difference of two events identified
by the region. This gives a countably supported cylinder around $x$
all of whose points miss the region. Intersecting countably many killed
events shows that $x$ detects countable joins of regions here.

Suppose each $Z_n$ has price zero. For any small $K$, and any further
small $S$, there is a witness missing $Z_n$ and zero on $D\cup K\cup S$.
To miss the entire join, we have to satisfy a cylinder from **each**
of these families at once. Their supports can overlap.

1. Put $K_0=D\cup K$. Close a small coordinate set $S$ under the
   following search. Given $n$ and prescribed bits on a countable
   subset of $S$, seek a witness cylinder missing $Z_n$, with witness
   zero on $K_0$, compatible on the overlap with the prescribed bits.
   When one exists, include its support in $S$. Evaluating the
   well-founded search trees produces such a small $S$.
2. For each $n$, choose an external witness zero on $K_0\cup S$ with
   support $t_n$. Reserve zeros on $\bigcup_n(t_n\cap S)$, a countable
   subset of $S$.
3. Inside $S$, extend the countable partial assignment at stage $n$ to
   cover a witness cylinder missing $Z_n$. The external witness is
   compatible on every overlap by the reserved zeros. Closure of $S$
   therefore supplies a compatible cylinder with support inside $S$.
4. Take the union of assignments, using zero elsewhere. The resulting
   point is zero on $K_0$ and misses every $Z_n$, hence their join.

This proves the hard implication. See
[CountableAmalgamation.lean](../LocaleLean/Integration/CountableAmalgamation.lean),
[WideCube.lean](../LocaleLean/Integration/WideCube.lean) and
[WideExtensions.lean](../LocaleLean/Integration/WideExtensions.lean).

## Fixing every zero region too

For any finite law admitting a cocontinuous extension $\nu$, send an
arbitrary extension $\rho$ to $(\nu+\rho)/2$. This preserves and
reflects pointwise order, and all the images have exactly the zeros
of $\nu$, since $\rho\le\nu$. They have the same prices on opens.
The midpoint is cocontinuous iff $\rho$ is, by uniqueness and
cancellation.

Apply this to $\nu=\eta_I$, $\rho=\eta_\varnothing$. Even the open
prices **together with the embedded zero regions** do not decide whether
a given extension preserves filtered meets. In particular the formula
for relative rarity in the [extension theorem](BOOLEAN_EXTENSION.md#returning-to-the-null-order)
cannot by itself imply cocontinuity. See
[ExtensionMixtures.lean](../LocaleLean/Integration/ExtensionMixtures.lean),
`midpoint_order`, `midpoint_zeros`, `midpoint_cocontinuous` and
`same_zeros_different_continuity`.


## Points without a countable basis

For any point $p$ of **any** σ-frame $X$, the following are equivalent.

1. Its atom $P=\ker p$ has positive price under some finite law on
   regions.
2. $\delta_p$ admits a cocontinuous extension.
3. If $P\le\bigvee_n A_n$ then $P\le A_n$ for some $n$.
4. Statement 3 holds for closed regions alone.
5. Whenever every $u_n$ is true at $p$, there exist a true report $a$
   and a false report $b$ with $a\le b\vee u_n$ for every $n$.

A charged atom must detect countable joins by stable σ-continuity
applied to cuts of finite partial joins. The Boolean price for a Dirac
law is exactly the indicator of $P\le A$. Thus detection makes it
a σ-valuation, and it is then cocontinuous. For 4 implies 5,
$P$ misses each $F_{u_n}$, so their join identifies a true $a$
with a false $b$. This gives $a\vee u_n=b\vee u_n$ for each $n$.
For 5 implies 3, suppose $P$ misses each $A_n$. Choose a true $u_n$
and a false $v_n$ identified by $A_n$. Enlarge the false $b$ supplied
by 5 to $w=b\vee\bigvee_n v_n$. Then $a\vee w$ and $w$ agree on
every $A_n$ and differ at $p$, as required.

See [PointJoins.lean](../LocaleLean/Integration/PointJoins.lean) and
[PointNeighborhoods.lean](../LocaleLean/Integration/PointNeighborhoods.lean),
`point_iff_charged`, `point_iff_detects` and `boolean_iff_refines`.

## An extension with no canonical extension

Take any pointed logic $(Y,p)$ and attach the large cube at $p$.
The logic $W$ consists of pairs $(e,u)$ of cube events and opens
of $Y$ such that $o\in e$ iff $p(u)$. Both projections are onto.
The common truth value defines a point $q$ of $W$.

The condition for charging the joint atom is exactly the conjunction
of the two conditions on the original points. Necessity follows by
direct image along either inclusion. It preserves joins and reflects
the relevant comparisons because the projection is onto. For
sufficiency, use condition 5 separately on both components. Pairing
the two true witnesses, and the two false ones, gives witnesses in
$W$. The cube origin passes. Thus the joint atom can be charged
exactly when the original $p$ can.

Yet **$\delta_q$ always has a σ-valuation extension**. Take inverse
image of a region along the cube inclusion and apply
$\eta_\varnothing$. Inverse image preserves the bounds and finite
lattice operations. For countable joins we need two additional facts.

* Every cube evaluation away from $o$ still detects countable joins
  in $W$. Intersect the countably many true cube events, then
  require one coordinate witnessing $x\ne o$. The resulting event
  paired with bottom on $Y$ works as the true witness in condition 5.
* If a cube region contains every $x\ne o$ vanishing on a given small
  set, it also contains $o$. For any two events identified there,
  take the union of their countable supports and the prescribed small
  set. Turning on a bit outside that union gives a point testing the
  two events exactly as $o$ does.

Consequently, whenever the inverse image of a countable join is accepted,
the join of the inverse images is accepted too. This is the implication
needed for σ-continuity. It avoids assuming arbitrary inverse images of
regions preserve countable joins.

Use the rational cut for $p$. Every finite region law now assigns
**zero** to the atom at $q$. The extension still reads $\delta_q$ on
every observable. There is no cocontinuous extension. See
[PointWedge.lean](../LocaleLean/Integration/PointWedge.lean),
[WidePush.lean](../LocaleLean/Integration/WidePush.lean) and
[WideWedge.lean](../LocaleLean/Integration/WideWedge.lean),
`joint_iff`, `pulled_join`, `attached_opens`, `no_charge` and
`extension_without_canonical`.

### No common probability upper bound

Join two copies of this last example at their distinguished points.
The two component regions $A,B$ cover the whole and intersect
exactly in the joint atom. Indeed a pair of tests agreeing at the
joint point can be connected by a third test using the first
coordinate of one and the second coordinate of the other.
The joint atom still cannot be charged, so **every** region
probability $\rho$ satisfies $\rho(A)+\rho(B)=1$.

Using each cube in turn gives extensions of the same observable
Dirac law, one full on $A$ and one full on $B$. No region probability
dominates both, even without prescribing its observable restriction.
See [IncompatibleExtensions.lean](../LocaleLean/Integration/IncompatibleExtensions.lean),
`parts_meet`, `parts_total` and `incompatible`.
