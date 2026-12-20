# Maps reconstructed from their action on exceptions

Write $L=S(X)$ for the region lattice, $P$ for the null regions and
$Q$ for the exact null regions, including bottom. Here exact means a
countable meet of opens. We first state the answer for the random
coin logic. A coframe map preserves finite joins and arbitrary meets,
including the empty ones.

**The exact order by itself determines the whole monoid of coframe
maps.** A function $f:Q\to Q$ extends to a coframe map $F:L\to L$
iff it has all four properties below. The extension is then unique.

1. It preserves bottom.
2. It preserves binary joins.
3. It preserves nonempty countable meets.
4. For every $a,b\in Q$, if $a\wedge f(q)\le b$ for every $q\in Q$,
   then $a\le b$.

All four properties are expressed in the partial order. The last says
that intersections with the range jointly detect comparisons. In
particular every order automorphism extends, and its inverse extends
to the inverse. Adjoining the original observable family selects
precisely those coframe maps taking members of the family to members
as the pullbacks of locale maps. See also the
[ordinary stream version](STREAM_SYMMETRIES.md).

## Why the four tests work

Use the reconstructed lattice, so a test can be identified with its
image. Define

$$
 M(x)=\bigwedge_{q\in Q,\ x\le q} f(q),\qquad
 F(x)=\bigvee_{p\in Q} M(x\wedge p).
$$

Only the values of $M$ on null pieces are needed. Each such piece is
the meet of its exact supersets. This forces $M$ on all pieces for
any extending coframe map. The argument for $F$ is subtler, since
coframe maps need not preserve the join in its definition.

* On bounded pieces, $M$ preserves nonempty arbitrary meets. To
  compare a meet with an exact test on the right, express the pieces
  as meets of upper tests. A countable subfamily suffices for that
  comparison by the countable witness property in the **dual** frame.
  Now use condition 3. Binary joins are preserved by the coframe law
  and condition 2.
* Condition 4 implies $\bigvee_q f(q)=1$. For each target test $a$,
  the cut of this join by $a$ is bounded by $a$ and therefore
  determined by its upper tests. Each such upper test is above $a$
  by condition 4. The target tests cover the whole.
* Every countable list of exact null tests has a common exact null
  upper bound. Therefore the joins defining $F$ are countably
  directed. In the target lattice there are enough regions with the
  countable subcover property to detect inequalities. Any such region
  below a countably directed join lies below one term. This gives
  the crucial equality
  $$F(x)\wedge f(p)=M(x\wedge p).$$
  Indeed a detecting region below the left side is below some
  $M(x\wedge q)$ and below $M(p)$, so it is below their meet.
* The cut equality and the cover prove preservation of arbitrary
  meets by comparing locally. Binary joins follow from the formula
  and finite distributivity. Any other extension has the same cuts
  against every $f(p)$ and hence agrees everywhere.

This proof uses two countable selection principles with different
variance. It never distributes a fixed meet over an unrestricted join.

For the **necessity** of coverage, there is a general lemma. Suppose
the source admits countable open covers whose individual prices are
arbitrarily small and the target logic has a countable basis. The
direct image (left adjoint of $F$) of each target clear sublocale
associated to a principal ideal is null. Choose one cheap open for
each basis test needing separation, with summable price bounds. Their
join covers that image. The clear sublocales detect comparisons,
so the images under $F$ of the null pieces cover locally. The exact
pieces are cofinal among null pieces.

The general theorem applies to $f:Q_\mu\to Q_\nu$ on fitted logics
$X,Y$ when nulls cover both, σ-ideals in $X$ are principal and $Y$
has a countable basis. No finiteness or faithfulness is required for
the **extension test**. To conclude that every coframe map induces
such an $f$ one needs preservation of nulls. This holds in particular
for the coin logic, since a faithful finite reference law there makes
its nulls null for every transported finite law.

See [ExactActions](../LocaleLean/SigmaSublocale/ExactActions.lean)
(`Order.TestAction`, `cut`, `existsUnique`),
[NullMaps](../LocaleLean/Integration/NullMaps.lean)
(`image_clear_null`, `from_null`, `ext_exact`),
[ExactMaps](../LocaleLean/Integration/ExactMaps.lean)
(`SigmaValuation.exact_action_iff`) and
[CoframeLaws](../LocaleLean/Integration/CoframeLaws.lean).

## Starting with the full null order

An independent answer on $P$ need not specify its exact suborder.
Form $B=\mathcal B(P)$ as in [null reconstruction](NULL_RECONSTRUCTION.md)
and identify $p$ with its principal ideal. For $f:P\to P$ put

$$E(I)=\bigvee_{p\in I}\downarrow f(p)\quad\text{in } B.$$

Require preservation of bottom, binary joins and **all** nonempty
meets, and require the images to cover locally in $B$. Finally impose
the cut condition

$$E(I)\wedge\downarrow f(p)\ \le\ \downarrow f(r)
\quad\text{when } I\wedge\downarrow p=\downarrow r.$$

The element $r$ always exists by bounded-join closure. The reverse
inequality follows from monotonicity. These conditions are necessary
and sufficient for an extension, and $E$ is the unique extension.
A coframe map is a locale pullback exactly when it preserves the
chosen opens in the forward direction. For a locale isomorphism
check the inverse as well.

See [PieceActions](../LocaleLean/SigmaSublocale/PieceActions.lean),
[CoinActions](../LocaleLean/Integration/CoinActions.lean)
(`action_iff`, `logic_action_iff`, `coframeActions`) and
[CoframeMaps](../LocaleLean/SigmaSublocale/CoframeMaps.lean).

## Direct image and a counterexample

Let $D\dashv F$. Direct image sends all null pieces to null pieces
iff the action on $Q$ has **cofinal range**. For if $p\le F(q)$,
then $D(p)\le q$. Conversely, enlarge a null $D(p)$ to an exact null
and use adjunction.

For a stream representative $f$ of $F$ there is an ordinary formula.
For a region represented by $A$ and any finite law $\nu$
corresponding to $\rho\ll m$,

$$
 \nu^*(D[A])=\min_{S\text{ conull }G_\delta}
                \rho^*(f[A\cap S]).
$$

The same $S$ works for all finite laws for that input $A$. For the
upper estimate on the region price, enclose the ordinary image in
opens and use adjunction. For equality take a common $G_\delta$
envelope $[B]$ of $D[A]$ of the same price for every finite law.
Such an envelope is obtained using a faithful reference law. By
adjunction $A\subseteq f^{-1}B$ modulo $\mathcal E$, yielding the
required $S$. The formula uses outer measure for the ordinary image.

Thus the cofinality test says that for every ordinary outer null
set $A$ there is a conull $G_\delta$ set $S$ for which $f[A\cap S]$
is null. The set $S$ can depend on $A$. For the implication dealing
with arbitrary outer null sets, first enlarge one to a null $G_\delta$.

**Even a fair-law preserving locale map can project an exact null
onto the whole.** Split the coin stream into even and odd coordinates.
Take the inverse image under the odd projection of a nonzero exact
null. Its direct image under the even projection is top. Indeed, a
countable union of closed product null sets has sections in
$\mathcal E$ for almost every even stream by Fubini. The odd test is
outside $\mathcal E$, so no proper observable open in the even
coordinates can contain the projection. Fittedness finishes the proof.
In particular the action by inverse image need not be cofinal.

See [StreamImages](../LocaleLean/Integration/StreamImages.lean)
(`exactActions`, `image_null_iff`, `Pulls.image_min`, `Pulls.cofinal_iff`),
[CommonEnvelope](../LocaleLean/Integration/CommonEnvelope.lean) and
[Interleaving](../LocaleLean/Integration/Interleaving.lean)
(`sections`, `onto`, `projects_null_onto`).
