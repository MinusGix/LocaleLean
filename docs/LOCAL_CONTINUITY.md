# When all observations become continuous together

Let $X$ be a countably based fitted σ-frame carrying a faithful
finite valuation. Put $L=\mathcal S(X)$ and write $O_u,C_u$ for
the open and closed sublocales associated to $u$. A valuation is
faithful here if it is strictly increasing on comparable elements.

**Simultaneous continuity.** Suppose $Y$ is regular and
$F:\mathcal S(Y)\to L$ preserves arbitrary meets and finite joins.
There is a greatest $v\in X$ such that
$$
   \forall y\in Y\quad O_v\wedge F(O_y)\ \text{is open in }X.
$$
This $v$ is dense. The quantifier includes every observation, even
when $Y$ has no countable basis or specified law. Density does not
imply full price. The argument works again inside every region of $X$
that supports a faithful finite law.

Two consequences are [reconstruction from one shift](SHIFT_RECONSTRUCTION.md)
and a [description of all coframe maps and isomorphisms by countable
partitions](PIECEWISE_MAPS.md). Here is the selection argument used
in both. The theorems on this page are checked in Lean.

## Why a common patch is a problem

Each complemented region has some nonempty part of any nonempty
closed region where the answer is constant. Intersecting all such
patches for different questions would give no reason for any
relatively open part to survive. Instead, assume there is an open
where every subpatch fails. Combine a sequence of questions into a
**single** test that cannot be decided anywhere on one nonempty closed
part. The obstruction to this construction is precisely what yields
continuity.

## The abstract test

Let $B$ be a Boolean algebra. Take a family $T$ of designated opens,
containing $1$, closed under binary meets and admitting a largest
open $I(x)$ below each $x$. Require the following decision property.
For every $z\in T$ different from $1$ and every $x\in B$ there is
$v\in T$ with $v\nleq z$ such that $v\wedge\neg z$ is below $x$ or
below $\neg x$. A countable sequence of basic opens must separate
comparisons in $T$. If $v\nleq z$ then some basic $w\le v$ satisfies
$w\nleq z$.

Take a strictly increasing modular price $p:B\to\mathbb R$ with
$p(0)=0$ and any Boolean subalgebra $S$ of questions. For increasing
sequences in each of $T$ and $S$ require an upper bound whose price
is the supremum of the sequence of prices. For $T$ take this bound
in $T$. For $S$ it may be anywhere in $B$.

Then every nonzero $u\in T$ contains a nonzero $v\in T$ with
$v\wedge x\in T$ for **all** $x\in S$.

See [BooleanTopology](../LocaleLean/Integration/BooleanTopology.lean)
and [LocalContinuity](../LocaleLean/Integration/LocalContinuity.lean),
`Order.BooleanTopology.patch`. The abstract hypotheses use no
complete Boolean algebra or countable generation of $S$.

## Getting a split at arbitrarily small cost

Write $E(x)=I(\neg x)$ for the exterior and
$D_V(x)=E(V\wedge E(x))$ for the exterior after insisting that
$x$ have a negative answer on the remaining open part of $V$.
When $x,y$ are disjoint and $V$ is open,
$$ D_V(x)\wedge D_V(y)=E(V). $$
Indeed the left side contains $E(V)$. If it met $V$, a smaller
nonempty open could decide $x$. It would then miss $x$ or miss $y$,
contradicting membership in the corresponding exterior $D_V$.

Call $x$ a crossing on $W$ when $W\wedge x\nleq D_W(x)$. This implies
$W\wedge E(x)\ne0$. If neither $x$ nor its complement crosses,
the identity just proved gives $W\wedge x=W\wedge D_W(x)$, an open.
So if every nonempty open inside $u$ fails continuity, every such $W$
has a crossing in $S$.

For any open $V$ and $\delta>0$ we may even require
$$ p(y)+p(D_V(y))-p(E(V))<\delta. $$
To see this, among $x\in S$ with $W\wedge E(x)\ne0$ choose one
within $\delta$ of the supremum of $p(x)+p(D_V(x))$. Find a crossing
on $W\wedge E(x)$ and cut it by $\neg x$ to obtain $y$. This still
crosses on $W$, and $x\vee y$ remains eligible. By disjointness,
modularity and the displayed exterior identity, replacing $x$ by
$x\vee y$ increases the sum by at least
$p(y)+p(D_V(y))-p(E(V))$. This proves the estimate using only finite
additivity.

See [BoundaryChoice](../LocaleLean/Integration/BoundaryChoice.lean)
and [BoundaryPrice](../LocaleLean/Integration/BoundaryPrice.lean),
`NowhereOn.more` and `NowhereOn.cheap`.

## Keeping the answers through the limit

Maintain an open $V\le u$, a test $A\in S$ disjoint from $V$, and a
strict bound
$$ p(A)+p(Z)<c<p(1),\qquad Z=E(V). $$
Start with $V=u$ and $A=0$. Visit every basic open $w$. If it misses
$V$, then $w\le Z$ permanently. Otherwise choose a cheap crossing $y$
on $w\wedge V$ with $\delta$ equal to the slack. Replace $A$ by
$A\vee y$ and $V$ by $V\wedge E(y)$. The new $Z$ is $D_V(y)$ for
the old $V$, so the price stays below $c$. With the new values,
$$ w\wedge A\nleq Z,\qquad w\nleq A\vee Z. $$
The first inequality follows from crossing. The second follows
because $w$ meets the new $V$, disjoint from both $A$ and $Z$.

Lower the bound while keeping it above the current price sum and
strictly below both
$$
  p(A)+p(Z\vee(w\wedge A)),\qquad
  p(A\vee Z\vee w)+p(A\wedge Z).
$$
Strict increase and modularity give room. These are lower bounds on
the cost of losing the first or the second inequality respectively,
even for arbitrary later upper bounds of both $A$ and $Z$.

At the countable limit choose the price-preserving upper bounds
$A_\infty\in B$ and $Z_\infty\in T$. The sum of their prices is at
most every earlier bound. This follows by comparing any two sequence
indices at a common later index. In particular $Z_\infty\ne1$.
Every basic open surviving on $\neg Z_\infty$ meets both $A_\infty$
and its complement there. The decision property and the basis give
a contradiction.

See [BoundaryPersistence](../LocaleLean/Integration/BoundaryPersistence.lean),
[BoundarySequence](../LocaleLean/Integration/BoundarySequence.lean)
and [LocalContinuity](../LocaleLean/Integration/LocalContinuity.lean).

## Why the hypotheses hold for regions

Use the Boolean algebra of all complemented regions and the actual
open regions as $T$. Principality of σ-ideals gives the interior.
For the decision property take the least dense sublocale of $C_z$.
It is nonempty when $z\ne1$ and cannot be below both a test and its
complement. Failure of containment on one side gives a relatively
open patch disjoint from that side by the clear congruence formula.
The finite fitted outer price is strictly increasing on complemented
regions by faithfulness. Countable joins of opens are complemented,
and the extended valuation is continuous on increasing sequences.
See [RegionTopology](../LocaleLean/Integration/RegionTopology.lean)
and [RegionContinuity](../LocaleLean/Integration/RegionContinuity.lean).

For clopen-generated $Y$ use the images of its clopens for $S$.
A coframe map preserves the countable joins needed here because the
complement of a countable join of opens is the meet of their closed
complements. The join remains valid after restriction to every region.
This also carries continuity on the clopens to continuity on all opens.

For general regular $Y$ first identify observations having equal image.
The local join laws descend to this σ-frame quotient. Regularity
passes to the quotient and the image inherits a faithful finite law
from the complemented regions. Thus the image is clopen-generated by
[clopen interpolation](../LocaleLean/Integration/RegularLogic.lean).
Finally the opens of simultaneous continuity form a σ-ideal. Its largest
member exists, and the patch theorem makes it dense.

See [ObservablePatches](../LocaleLean/Integration/ObservablePatches.lean),
[ObservableImage](../LocaleLean/Integration/ObservableImage.lean),
[RegularPatches](../LocaleLean/Integration/RegularPatches.lean)
and [ContinuityDomain](../LocaleLean/Integration/ContinuityDomain.lean).
The proof works for any assignment of complemented regions satisfying
the local join laws, with no ambient map specified.
