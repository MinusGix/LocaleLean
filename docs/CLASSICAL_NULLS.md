# Ordinary streams, exact exceptions and the size of a null cover

Let $\Omega=2^{\mathbb N}$, with product topology and fair law $m$.
We use two classical σ-ideals of sets of streams.

* $\mathcal N$ consists of all sets of outer measure zero.
* $\mathcal E$ consists of all subsets of countable unions of closed
  sets of measure zero.

The second ideal controls **comparison of exact exceptions**. The
first controls **cofinality, covers and the number of rigid marks**.
These are different roles. A dense null $G_\delta$, for example, lies
in $\mathcal N$ and cannot belong to $\mathcal E$ by the Baire category
theorem. Every closed null is nowhere dense for the fair law.

Let $L$ denote the sublocale lattice of the random coin locale, $P$
the order of all null pieces, and $Q$ the order of exact exceptions,
including bottom. The reconstruction and cardinal statements below
have Lean proofs. The Baire observation is a classical illustration.

## A presentation entirely in ordinary sets

For an ordinary $G_\delta$ set $A=\bigcap_i U_i$, put
$[A]=\bigwedge_i O(qU_i)$, where $q$ maps ordinary opens to the
random quotient. Then

$$
 [A]\le[B]\quad\Longleftrightarrow\quad A\setminus B\in\mathcal E,
 \qquad \mu^*([A])=m(A).
$$

In particular, representatives are unique modulo $\mathcal E$ and
$[A]=0$ iff $A\in\mathcal E$. The ordered quotient of all $G_\delta$
sets is exactly the $G_\delta$ part of $L$. Restricting to **null**
$G_\delta$ sets gives $Q$. Thus, writing $G$ for the ordered quotient
of ordinary null $G_\delta$ sets by $\mathcal E$,

$$P\simeq\mathcal F_\sigma(G),\qquad
 L\simeq\mathcal B(\mathcal F_\sigma(G)).$$

The first operation uses nonempty upper families closed under nonempty
countable meets, ordered by reverse inclusion. The second uses lower
families closed under bounded joins including the empty join.
See [exact reconstruction](EXACT_RECONSTRUCTION.md) for why both
operations are needed. Arbitrary regions need not have individual
$G_\delta$ representatives, and an arbitrary sublocale join need
not correspond to a union of sets.

This presentation also yields a [description of symmetries by ordinary
maps](STREAM_SYMMETRIES.md). The two directions of a symmetry need
not preserve continuity together, even when all fair prices are fixed.
See the [one-sided example](REGULAR_PRESENTATIONS.md#an-invertible-action-with-only-one-direction-observable).

### Proof of comparison

It suffices to compare $A$ with an ordinary open $V$. If
$[A]\le O(qV)$, the corresponding inequality before passage to the
random quotient includes the random part as a meet of full-price
opens on the left. The target open is Lindelöf in the dual frame.
Thus countably many of those full-price conditions suffice. Evaluate
at any ordinary point satisfying all the conditions and belonging to
$A$. It must belong to $V$. This covers $A\setminus V$ by the closed
null complements of the selected conditions.

Conversely adjoin to the $U_i$ the open complements of a prescribed
countable closed null cover of $A\setminus V$. They are top on the
random part. If the implication to $V$ fails, choose nested ordinary
clopens on which it continues to fail, adding one more condition at
each step. This works because restriction distributes over countable
joins of open tests. The clopens minus $V$ are nested nonempty compact
sets. A point in their intersection contradicts the prescribed cover.
Taking countably many targets proves the comparison for $B$. Ordinary
outer regularity and the fact that every small set is null give the
mass formula.

See [StreamEnvelopes.lean](../LocaleLean/Integration/StreamEnvelopes.lean),
`stream_witness`, [ClosedNullIdeal.lean](../LocaleLean/Integration/ClosedNullIdeal.lean),
`region_le_iff` and `region_mass`, and
[StreamPresentation.lean](../LocaleLean/Integration/StreamPresentation.lean),
`gdeltaIso`, `exactIso`, `piecesIso` and `latticeIso`.
[StreamRegions.lean](../LocaleLean/Integration/StreamRegions.lean)
introduces `Rep A Z`, allowing any set congruent to a $G_\delta$
modulo $\mathcal E$. It proves compatibility with finite unions,
countable intersections and complements when the region has a complement.

## How many null pieces suffice?

Write $\operatorname{add}(\mathcal N)$ for the least size of a
family in $\mathcal N$ whose union has nonzero outer measure. Write
$\operatorname{cof}$ for least size of a cofinal subset. Here
$\mathcal N$ has literal inclusion as its order. With
$\mathfrak c=2^{\aleph_0}$, the results are

| Quantity | Value |
|---|---|
| Size of $Q$ | $\mathfrak c$ |
| Size of $P$ | $2^{\mathfrak c}$ |
| Cofinality of either order | $\operatorname{cof}(\mathcal N)$ |
| Least size of an unbounded family in either order | $\operatorname{add}(\mathcal N)$ |
| Least size of a family in either order joining to top in $L$ | $\operatorname{add}(\mathcal N)$ |
| Least number of null marks determining the observable family even with all prices given | $\operatorname{add}(\mathcal N)$ |
| Least number of exact null marks forcing the identity without prices | $\operatorname{add}(\mathcal N)$ |

The third through last rows concern orders and generating families.
They do not identify $\operatorname{add}(\mathcal N)$ with the least
number of ordinary null sets literally covering $\Omega$. No
continuum hypothesis is used.

### A stronger form of the Tukey comparison

In fact $\mathcal N,P,Q$ are pairwise Tukey equivalent. A Tukey pair
from $A$ to $B$ here is a pair of maps $f:A\to B$, $g:B\to A$ with
$f(a)\le b\Rightarrow a\le g(b)$. It sends unbounded families forward
and cofinal families backward. The exact order $Q$ is cofinal in $P$
by null envelopes.

For $A\in\mathcal N$ let $A^{\rm fin}$ contain all finite modifications
of members of $A$. It is null, since it is a countable union of
measure-preserving translates. Form the orbit hull

$$
 J(A)=\bigwedge\{O(qU):U\text{ open},\ A^{\rm fin}\subseteq U\}.
$$

It is null by outer regularity. The map $J$ is monotone and cofinal.
Indeed for any $p\in P$ select ordinary opens $U_n$ of price tending
to zero with $p\le O(qU_n)$. The set $A_p=\bigcap_n U_n$ is null.
The comparison proof shows $p\le J(A_p)$. In particular $A_p\subseteq A$
implies $p\le J(A)$, giving the first Tukey pair.

The key strengthening for the opposite direction is

$$
 Z<1\quad\Longrightarrow\quad
 \exists E_Z\in\mathcal N\quad\forall A\in\mathcal N,\quad
 J(A)\le Z\ \Longrightarrow\ A\subseteq E_Z .
$$

Take a proper open $u$ above $Z$ with largest ordinary representative
$U$. For each basic cylinder $B$ not contained in $U$, $B\setminus U$
has positive measure. Its saturation under finite modifications is
conull by the zero-one law. Outside a **single** null set, the finite
modifications of $x$ therefore visit all these basic parts of the
closed support. Any open containing that orbit contains, on the random
quotient, the smallest dense sublocale of $F_u$. Indeed its failure
to be dense there would give a missing basic part. If $x\in A$, the
whole orbit belongs to $A^{\rm fin}$. Thus $J(A)$ contains this
nonzero part disjoint from $O_u$ and cannot be below $Z$.

This proves both the second Tukey comparison and the stronger fact

$$\bigvee_{A\in\mathcal A}J(A)=1
   \quad\Longleftrightarrow\quad
   \bigcup\mathcal A\notin\mathcal N.$$

A countable orbit is itself small. The construction takes a meet
over **all open neighborhoods** of the orbit. It does not assign a
point of the random locale to each stream.

See [FiniteChanges.lean](../LocaleLean/Integration/FiniteChanges.lean),
[Supports.lean](../LocaleLean/Integration/Supports.lean) and
[NullComparison.lean](../LocaleLean/Integration/NullComparison.lean),
`toPieces`, `toStreams`, `orbitHull_bounded` and `orbitHull_covers_iff`.

### Covers, determining marks and cofinality

A family of null marks **covers** when its members join to top.
Equivalently the only bounded-join ideal containing every mark is top.
A determining family for the original coin logic must cover, by
[localized switches](OBSERVABLE_RECOGNITION.md#what-a-mark-says).
The Tukey comparison gives the lower bound. Orbit hulls turn a least
unbounded family of ordinary nulls into a cover attaining it. Enlarge
each hull to an exact exception. Then mark the intersections of these
exceptions with each bit test. A symmetry fixing the marks fixes every
bit, since a complemented cut preserves arbitrary joins. These cuts
are exact. Their cardinality is unchanged by the countable multiplier.

A cofinal set of marks need not determine the logic, **even if all
its members are dense and exact**. Take the dense exact pieces fixed
by the first-bit flip. For any null piece choose an exact upper bound,
enlarge it to a dense exact one and join it with its flipped copy.
The resulting fixed pieces are cofinal. A switch which performs that
flip just on a suitable invariant closed region fixes every region
fixed by the full flip. By varying the switch one obtains continuum
many distinct observable families, all preserving the fair prices.
In particular, coverage by itself is insufficient for arbitrary
markings. It is sufficient for lower families of marks.

See [NullCardinals.lean](../LocaleLean/Integration/NullCardinals.lean),
`null_cofinality`, `exact_cofinality`, `min_cover` and `min_rigid_exact`,
and [CofinalMarks.lean](../LocaleLean/Integration/CofinalMarks.lean),
`fixed_cofinal`, `LocalSwitch.many` and `LocalSwitch.not_determining`.

The classical ideal $\mathcal E$ is studied, for example, by
Bartoszyński and Shelah in *Closed measure zero sets*. The comparisons
here are proved directly for the two specified orders on fair-coin
streams. No attribution of these particular locale statements to that
literature or claim of priority is intended.
