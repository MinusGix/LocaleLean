# Which regions could be observable?

Let $P$ be the abstract order of null pieces of the random fair-coin
locale. Form $B=\mathcal B(P)$, the
[bounded-join completion](NULL_RECONSTRUCTION.md), using order alone.
The lattice remembers a class of possible interpretations of the coin
observations. It does not single out one of them.

**The test below uses just a subset $S$ of $B$.** It decides whether
$S$ could be the family of open sublocales of the original random
coin logic under a change of coordinates. The same test works if all
outer prices are supplied and coordinates have to preserve every one.
It concerns an *unlabeled* family. Requiring a particular price for each
named observation imposes extra constraints.

| Question about the original coin logic | Answer |
|---|---|
| Which regions occur as opens in some interpretation? | Exactly the complemented elements of $B$ |
| Which occur in every interpretation? | Exactly $\bot,\top$ |
| Can any finite set of complemented elements be clopen together? | Yes |
| Does this extend to countable sets? | Some sequences cannot even be simultaneously open |
| How many families survive after fixing every mass and any finite list of regions? | Exactly continuum many |
| Can countably many marked null pieces distinguish the original family? | No, even with all masses |
| Can countably many marked regions do so? | Yes, the individual bit tests suffice |

The interpretation class matters. There are other σ-frames with this
same measured lattice. [The logic of random coins](COIN_LOGIC.md)
gives a classification among countably based regular presentations
and constructs a countably based nonregular counterexample.
For arbitrary presentations see [all observable logics](ALL_LOGICS.md).
A [pair of prices](PRICE_RECONSTRUCTION.md) recovers the actual
coin family under a separation hypothesis on their likelihood ratio.

## A test with no names for the opens

Check the following conditions on $S\subseteq B$.

1. $S$ contains both bounds and is closed under binary meets, binary
   joins and countable joins in $B$.
2. For $v_n\in S$ and **every** $z\in B$,
   $$z\wedge\bigvee_n v_n=\bigvee_n(z\wedge v_n).$$
3. There are $c_i\in S$ for $i\in\mathbb N$ with complements in $S$.
   For $a,b\in S$, if every $c_i$ below $a$ lies below $b$, then
   $a\le b$. This says the $c_i$ form a countable clopen basis.
4. Every $y\in B$ is the meet of the members of $S$ above it.
5. For each $u\in S$ different from top, there is a single $z\ne\bot$
   in $B$ below **all** $v\in S$ satisfying
   $$\forall a\in S,\quad a\wedge v\le u\ \Longrightarrow\ a\le u.$$
   In words, all tests dense on the closed part left by $u$ have a
   common nonempty witness.

The Lean predicate is `Observable.IsFamily`. If $S_0$ is the actual
family, then [`family_iff` and `family_iff_unmeasured`](../LocaleLean/Integration/ObservableFamilies.lean)
prove

$$
 S\text{ passes}\quad\Longleftrightarrow\quad S=e[S_0]
 \text{ for an order symmetry of }P
 \quad\Longleftrightarrow\quad
 S=d[S_0]\text{ for a symmetry preserving all outer masses}.
$$

The action on $B$ takes each ideal to its image. It is equivalent to
the full order action on the sublocale lattice. Indeed all lattice
symmetries preserve rarity, which is exactly nullity on this faithful
fitted space. In $B$ the rare elements are precisely the principal ideals.
Restriction and extension are inverse in
[NullObservables.lean](../LocaleLean/Integration/NullObservables.lean),
`rare_iff_principal` and `symmetryEquiv`.

## Why the last two conditions are exact

Here is the more general labeled theorem, proved in
[Observable.lean](../LocaleLean/SigmaSublocale/Observable.lean).
Let $X$ be any fitted σ-frame and $L$ any complete lattice. A proposed
map $o:X\to L$ must preserve both bounds and finite meets, and satisfy

$$
 z\wedge o(\bigvee_n u_n)=\bigvee_n(z\wedge o(u_n))\qquad(z\in L).
 \tag{1}
$$

For each $z$ form a region $\Phi(z)$ of $X$ by declaring

$$
 a\equiv_{\Phi(z)} b\quad\Longleftrightarrow\quad
 z\wedge o(a)=z\wedge o(b).
$$

Equation (1) supplies the σ-congruence law. Then $\Phi(z)\le O_u$
iff $z\le o(u)$, where $O_u$ denotes an actual open sublocale. Since
$X$ is fitted, $\Phi$ has right adjoint

$$
 E(Y)=\bigwedge_{Y\le O_u}o(u).
$$

**Injectivity** of $\Phi$ is exactly meet density of the proposed tests
in $L$, condition 4. **Surjectivity** is exactly the following witness
condition. For every proper σ-ideal $J$ in $X$ some nonzero $z$ is
below all $o(v)$ with

$$
 \forall a,\quad a\wedge v\in J\ \Longrightarrow\ a\in J .
$$

If $\Phi$ is onto, use the clear congruence of $J$. Conversely, for a
nonempty $Y$ take its zero class for $J$. Every neighborhood of $Y$
satisfies this density test. Thus some nonzero $\Phi(z)$ lies below
$Y$. If $\Phi E(Y)$ were smaller than $Y$, fittedness would give a
nonzero closed restriction of $Y$ disjoint from $\Phi E(Y)$. The
preceding argument supplies a nonzero $\Phi(z)$ inside this restriction.
But $\Phi(z)\le Y$ implies $z\le E(Y)$, a contradiction.

Hence the local laws, meet density and witnesses hold iff a unique order
isomorphism $\mathcal S(X)\to L$ carries every $O_u$ to $o(u)$.
This is `Observable.presentation_iff`. No injectivity or complement
assumption on $o$ is needed. If all σ-ideals are principal, the
witness condition reduces to 5. Applying this result to the σ-frame
carried by $S$ gives a presentation. The [measured classification](COIN_LOGIC.md)
then supplies the labels and accounts for the equality of the two orbits.

### Testing on pieces

For a labeled family $t:X\to B$ one can check (1) on $P$ itself.
Given $p\in t(\bigvee_n u_n)$, suppose $q\in P$ bounds every $r\le p$
with $r\in t(u_n)$ for some $n$. Require $p\le q$. This replaces
the calculation of a join of arbitrary ideals by an upper-bound test.
In condition 5 the witness can likewise be a nonbottom piece.
[IdealTests.lean](../LocaleLean/SigmaSublocale/IdealTests.lean)
gives the full predicate `Observable.PieceTests`. For the labeled
random opens, `CantorSpace.NullPieces.observable_iff` proves equivalence
to transport by a **unique** symmetry of $P$. For a set of opens without
labels, precomposition by a logic automorphism can leave the set unchanged.

### A failed candidate that passes the other tests

Map the random opens into the [Boolean fair-coin hull](../LocaleLean/Integration/BooleanCoin.lean)
and take the corresponding open sublocales there. The map is injective,
has the correct prices, obeys the local laws and has meet-dense image.
Yet the witness condition fails already at $u=\bot$. The random logic
has arbitrarily cheap dense opens. Every nonempty sublocale of the
Boolean hull has positive mass, so none can lie below all their images.
The missing-witness condition is essential for this general recognition
theorem.

The clear-element criterion of [Manuell's thesis](manuell_congruence_frames.pdf),
Lemma 3.44, Corollary 3.46 and Theorem 3.47, is closely related. It
characterizes congruential strictly zero-dimensional biframes by the
absence of missing clear elements. Here the input is an arbitrary
complete lattice and a candidate map of σ-frame tests. Equality after
restriction builds the comparison map, and simultaneous nonzero
witnesses detect the missing regions. This is a comparison of the
arguments, without identifying the two categories.

## Finite and countable requests

In the random lattice each nonzero complemented summand has a sublocale
lattice isomorphic to the whole. Splitting and reassembling the two
summands takes any nontrivial complemented region to any other one.
Apply this to a nontrivial open and to the closed complement of a
proper dense open. The latter is nonempty with empty interior. This gives
both the union and intersection of the possible families in
[CoinRegions.lean](../LocaleLean/Integration/CoinRegions.lean),
`possible_iff` and `necessary_iff`.

For finitely many complemented regions, split along the first nontrivial
one, apply induction to the restrictions on each side, then paste
the results into a fixed clopen partition. Include each requested
complement as well. All the requests become clopen together.

For a countable obstruction use the
[closed bounded-price patches](PROBABILITY_ZERO.md#a-closed-cover-that-misses-a-dense-region)
$F_n$ of the rare-block game. They are complemented and join to top,
yet a nonempty $D$ meets each $F_n$ in bottom. Condition 2 with $z=D$
excludes any single observable family containing all the $F_n$.
See [SimultaneousTests.lean](../LocaleLean/Integration/SimultaneousTests.lean),
`finite_clopen` and `countable_obstruction`.

## What a mark says

A mark fixes a named region **pointwise** under the competing symmetry.
Merely asserting that the region belongs to the eventual family is a
different request. A marking determines the original family when every
mass-preserving symmetry fixing the marks takes the family to itself.

* The opens $H_i$ for “bit $i$ is heads” determine the entire lattice
  action. Their complements and finite intersections give all cylinder
  tests, countable joins give all opens, and meets give all regions.
  Omit any one $H_i$ from this list and the family is undetermined, even
  with every price and all remaining bits fixed.
* Any finite list of arbitrary regions leaves exactly continuum many
  possible families. The same holds after fixing **all** regions below
  any one proper region, together with any finite list.
* For marks $S\subseteq P$, say $S$ covers if every bounded-join
  ideal containing $S$ is the top ideal, equivalently if
  $\bigvee S=\top$ in the reconstructed lattice. Every determining
  set of null marks covers. If $S$ is lower, coverage is also sufficient.
  For any cover $S$ the marks $p\wedge H_i$ for $p\in S$ and all $i$
  force the identity. Indeed a complemented cut preserves arbitrary
  joins, so their join for fixed $i$ is $H_i$.
* No countable family of null marks covers, since its join remains
  null. Even adding finitely many arbitrary marks to a noncover leaves
  continuum many interpretations.

See [ObservableMarks.lean](../LocaleLean/Integration/ObservableMarks.lean)
and [NullMarks.lean](../LocaleLean/Integration/NullMarks.lean).

**The least size of a determining family of null marks is
$\operatorname{add}(\mathcal N)$**, the additivity of the ordinary
null ideal on streams. This equals the least size of a cover and
can be achieved with exact exceptions fixing the full lattice action.
Conversely even a cofinal family of dense exact nulls may leave
continuum many possible observable families. See the
[proof and comparison of cardinals](CLASSICAL_NULLS.md#covers-determining-marks-and-cofinality).

### How to get continuum many different families

On a nonempty closed part with empty interior, a finite list of regions
can be decided simultaneously after shrinking the part. For each mark
either the part is already inside it, or fittedness supplies a smaller
nonempty closed part disjoint from it. To avoid a proper region $A$ as
well, adjoin to $A$ the smallest dense sublocale, which is rare. Their
join is still proper. Take a proper open neighborhood before shrinking.

Write the resulting part as $F_u$, so $u$ is dense and proper. Let $r_m$
flip exactly the coordinates in a mask $m\subseteq\mathbb N$. There is
an $n$ such that $u\vee r_m u$ is proper for every mask avoiding the
first $n$ coordinates. Otherwise approximate $u$ from below by finite
unions of cylinders $c$. Such a union is fixed by a sufficiently late
flip. If $u\vee r_m u=\top$, modularity gives
$1+\mu(c)\le 2\mu(u)$. Taking the supremum would force $\mu(u)=1$.

Now set $v=u\vee r_m u$. It is dense, proper and invariant. Use the
identity on $O_v$ and $r_m$ on $F_v$, as in
[the switch construction](NULL_RECONSTRUCTION.md#laws-survive-observable-opens-can-move).
This preserves every mass and fixes all the marks. In the new family
the old $H_i$ occurs exactly when $i\notin m$. Thus the **sets** of
observables differ. For the upper bound, every image of a bit is
complemented and hence $G_\delta$. It can be coded by a sequence of
opens, each with a countable basis code. The bit images determine the
symmetry, giving at most continuum many. These are the checked results
`arbitrary_tail`, `symmetry_codes` and `families_equiv`.
