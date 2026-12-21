# The exact exceptions already suffice

Let $Q$ be the ordered set of [exactly isolable null exceptions](EXACT_EXCEPTIONS.md)
of the random fair-coin locale. One can specify such an exception by a
finite-cost game whose infinite locus is exactly that region. Forget
the game. Keep only the order between the exceptions, including the
empty one.

**This smaller order determines the full sublocale lattice.** There
are $\mathfrak c$ exact exceptions, where $\mathfrak c=2^{\aleph_0}$,
and $2^{\mathfrak c}$ null pieces. One dense null region with no
nonempty exact part already contains $2^{\mathfrak c}$ dense null
regions with pairwise nonisomorphic internal sublocale lattices.
Their own σ-frames of opens are therefore pairwise nonisomorphic too.

The following reconstruction, cardinalities and nonisomorphism results
are proved in Lean, with classical choice. We do not infer a priority
claim from the formalization.

## Two steps, both intrinsic

Write $P$ for the order of all null pieces and $L$ for the full lattice.
Construct the following two orders from $Q$.

1. $\mathcal F_\sigma(Q)$ consists of upper families $F\subseteq Q$
   such that every countable subfamily has a common lower bound
   **in $F$**. The empty subfamily forces $F$ to be nonempty. Allow
   $F=Q$. Order these families by **reverse inclusion**.
2. Form $\mathcal B(\mathcal F_\sigma(Q))$ by taking lower families
   closed under every join existing in the first order, including
   the empty join. Use ordinary inclusion in this step.

Then

$$
 P\simeq\mathcal F_\sigma(Q),\qquad
 L\simeq\mathcal B(\mathcal F_\sigma(Q)).
$$

A piece $N$ is represented in the first step by $\{G\in Q:N\le G\}$.
Each exact exception becomes a principal upper family. In the second
step $A$ is represented by the filters of all null pieces below $A$.
Every null piece now corresponds to a principal lower family. See
[IntrinsicGDelta.lean](../LocaleLean/Integration/IntrinsicGDelta.lean),
`SigmaValuation.exactReconstruction` and `CantorSpace.NullPieces.fromExact`.

A null region with no exact part except bottom has the same exact
**lower** bounds as bottom. Its exact **upper** bounds still distinguish
it. In filter notation, absence of nonzero exact parts means that
bottom is the only common lower bound of $F$ in $Q$. A nonzero piece
of this kind has a proper, nonprincipal filter.

## Why no extra filters occur

The first step works on **any fitted σ-frame for any σ-valuation**,
with $Q$ the null $G_\delta$ sublocales. Recall that $G_\delta$ here
means a countable meet of open sublocales.

* Every null piece has an exact upper bound $G$, by the finite-cost
  game covering it. Intersect $G$ with each open neighborhood of the
  piece. These exact upper bounds have meet the piece by fittedness.
* Nonempty countable meets of members of $Q$ belong to $Q$.
* If a nonempty family of pieces has meet below some $G\in Q$, a
  nonempty countable subfamily has meet below $G$. This is the
  Lindelöf property in the dual order. The congruence frame is
  Lindelöf, complemented elements inherit this property, and so do
  countable joins in that frame. Open sublocales are complemented.

Take an admissible filter $F$ and form $N=\bigwedge F$. This meet is
null since $F$ is nonempty. If $N\le G\in Q$, take a countable
subfamily with meet below $G$. The filter supplies a member below
all the selected tests, hence below $G$. Upward closure gives $G\in F$.
Thus all and only the desired upper bounds occur.

The third property also **recognizes** the members of $Q$ inside $P$.
For the converse, apply it to the family of exact upper bounds of
$N$, whose meet is $N$. Countable closure then gives $N\in Q$.
One may phrase the property using only common lower bounds, so there
is no need for $P$ to have a top. Consequently every isomorphism of
exact orders extends uniquely to the corresponding null orders,
and every isomorphism of null orders restricts back. This is
`exactIsoEquiv`. On random coins the second step follows from the
[bounded-join theorem](NULL_RECONSTRUCTION.md). Its extra hypotheses
matter, as the [two almost-open experiments](NULL_COUNTEREXAMPLE.md)
illustrate.

[The abstract argument](../LocaleLean/SigmaSublocale/SigmaFilters.lean)
uses an order with nonempty meets and a subset satisfying the three
properties above. It applies even without fittedness if one replaces
$G_\delta$ by Lindelöf elements of the congruence frame. In that case
intersect the envelope with principal congruences imposing each equality
valid on $N$. They are complemented and jointly determine $N$. See
[MeetBasis.lean](../LocaleLean/SigmaSublocale/MeetBasis.lean).
For the dual Lindelöf results compare [Manuell's thesis](manuell_congruence_frames.pdf),
Corollaries 2.52–2.53.

## How much information is compressed?

Here is a concrete construction on random coins. Use pairwise disjoint
blocks of $n+2$ coordinates, all at least $n$. Let $E_n$ be the clopen
test that all coordinates of block $n$ are heads. Then

$$
 \mu(E_n)=2^{-n-2},\qquad \sum_n\mu(E_n)=1/2.
$$

For $S\subseteq\mathbb N$ put $u_S=\bigvee_{n\in S}E_n$ and let $K_S$
be the smallest dense part of the closed complement $F_{u_S}$. Every
$u_S$ is proper, so $K_S$ is nonzero and $K_S\nleq O_{u_S}$.

**Unused blocks.** If $v$ includes $E_n$ for arbitrarily late
$n\notin S$, then $K_S\le O_v$. Indeed suppose $a\wedge v\le u_S$.
For any basic prefix $b\le a$ take such an unused block beyond the
prefix. We have $b\wedge E_n\le u_S$. Flipping any coordinates of that
block fixes $b,u_S$. Taking the finite union over flips gives $b\le u_S$.
The basis yields $a\le u_S$, the clear-congruence criterion for the
assertion. This calculation takes place on random opens and makes no
assumption about points of the random locale.

Index the blocks by pairs $(i,j)$ of naturals. Reserve column zero.
For a real $s\subseteq\mathbb N$ choose one whole column of each pair
$2i+1,2i+2$ according to whether $i\in s$. Let $S_s$ be its chosen
blocks. For $s\ne t$, $S_t$ includes a whole column omitted by $S_s$,
so $K_{S_s}\le O_{u_{S_t}}$.

Write $D=K_\varnothing$ for the smallest dense sublocale. Define

$$
 Z_A = D\vee\bigvee_{s\in A}K_{S_s}
 \quad(A\subseteq\mathcal P(\mathbb N)).
$$

The unused-block calculation gives the readout

$$
 Z_A\le O_{u_{S_t}}\quad\Longleftrightarrow\quad t\notin A.
$$

Hence $A\mapsto Z_A$ is an order embedding. The calculation tests a
join against an upper bound. It needs no distribution of arbitrary
joins over a fixed meet.

All these dense regions lie below a single region

$$
 W=\bigwedge\{O_v:\forall k\ \exists j\ge k,\ E_{(0,j)}\le v\}.
$$

Indeed every $S_s$ omits the reserved column. Since the tail unions
of all events qualify as $v$, $W$ lies below their limsup and is
null by Borel–Cantelli. This common bound is important because arbitrary
joins of null regions can be positive. See
[BlockCodes.lean](../LocaleLean/Integration/BlockCodes.lean),
`core_le`, `read`, `embedding` and `universal_null`.

## Why the common bound has no exact part

A more general thinning lemma applies on any countably based σ-frame
with a faithful finite law. Let $E_j$ be clopens of arbitrarily small
price arbitrarily late in the sequence. For every nonempty
$Y=\bigwedge_i O_{U_i}$ there is an open $v$ containing arbitrarily
late $E_j$ with $Y\nleq O_v$. On a fitted base the nonempty part
$Y\wedge F_v$ is itself $G_\delta$.

Start with the largest open $v_0$ vanishing on $Y$. It is proper, and
each $U_i$ is dense on its closed complement, in the sense that

$$
 a\wedge U_i\le v_0\quad\Longrightarrow\quad a\le v_0.
 \tag{1}
$$

Adjoining a clopen to $v_n$ preserves (1) with the new bound. This
follows by meeting $a$ with the clopen's complement. The difficulty
is preserving (1) at the countable limit.

Enumerate $a_n=b_j\wedge U_i$ for a countable basis $b_j$ and all
pairs $j,i$. Keep a budget $r_n>\mu(v_n)$, starting at $\mu(\top)$.
Choose $\mu(v_n)<r_{n+1}<r_n$, also requiring

$$
 r_{n+1}<\mu(v_n\vee a_n)\qquad\text{if }a_n\nleq v_n .
$$

Faithfulness provides room. Adjoin a clopen $E_j$ with $j\ge n$
costing less than $r_{n+1}-\mu(v_n)$. At the limit
$v=\bigvee_n v_n$, continuity from below gives $\mu(v)\le r_{n+1}$
for every $n$. Thus $v$ is proper and $a_n\le v$ implies
$a_n\le v_n$. The stagewise condition (1) on each basic test now
gives (1) at the limit. The nonzero smallest dense part of $F_v$
is below every $O_{U_i}$, hence below $Y$. This proves the lemma.

Apply it to the reserved column. A nonzero $G_\delta$ below $W$
would have to lie below the very open $O_v$ supplied by the lemma.
See [ClopenThinning.lean](../LocaleLean/Integration/ClopenThinning.lean),
`avoidance` and `exact_avoidance`, and
[NullSize.lean](../LocaleLean/Integration/NullSize.lean),
`universal_no_gdelta`.

## Cardinalities and abstract types

The countable basis codes opens by subsets of $\mathbb N$. It codes
a sequence of opens by a subset of $\mathbb N^2$, giving the upper
bound $\mathfrak c$ on $Q$. For the lower bound take one null
$G_\delta$ envelope $G$ of $W$. The exact pieces $G\wedge O_{u_{S_s}}$
are pairwise distinct, as the $K_{S_s}$ distinguish them.

By fittedness every region is determined by its open neighborhoods,
so $|L|\le 2^{\mathfrak c}$. The codes $Z_A$ attain this upper bound
already in $[\bot,W]$. In contrast $[\bot,D]$ has size at most
$\mathfrak c$, since each part of the smallest dense region is the
restriction of an open. Both $D$ and $W$ are dense and have no nonempty
exact part. These are `exact_size`, `null_size`, `regions_size`,
`universal_size` and `different_intervals` in
[NullSize.lean](../LocaleLean/Integration/NullSize.lean).

One can also count the **isomorphism types**. Fix an abstract internal
lattice represented by some $Z_A$. For another copy, send each basic
open of the ambient space through restriction to that region and the
chosen isomorphism to the fixed lattice. Every image is complemented,
hence $G_\delta$ in the fixed fitted quotient. The quotient has a
countable basis, so the whole sequence of images has one real code.

The images determine all restrictions by countable joins. Two opens
agree on the candidate region exactly when their images are equal.
The code therefore determines the defining congruence of the region.
Each isomorphism type accounts for at most $\mathfrak c$ different
regions. If there were $\kappa<2^{\mathfrak c}$ types, then
$\kappa\cdot\mathfrak c\le\max(\kappa,\mathfrak c)<2^{\mathfrak c}$,
contradicting the embedding. This argument needs no continuum hypothesis.

The checked general bound is `SigmaSublocale.copies_bound`.
[RegionTypes.lean](../LocaleLean/Integration/RegionTypes.lean) proves
`distinct_types` and `distinct_logics`. An isomorphism of σ-frames
would transport all their sublocales, so the latter conclusion follows
from the former. Thus maximal diversity occurs even inside this one
null region, where [finite probability laws cannot live](PROBABILITY_ZERO.md).
