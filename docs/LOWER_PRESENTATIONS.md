# How many lower orders give the same reconstruction?

**The coin lattice has $2^{2^{\mathfrak c}}$ pairwise nonisomorphic
lower σ-ideals of nulls that reconstruct it by bounded-join ideals.**
Here $\mathfrak c=2^{\aleph_0}$. This is the cardinality of the entire
power set of the region lattice. All these families can be chosen to
exclude every nonempty countable intersection of regular regions.

There are two distinct conclusions. The abstract null order determines
the lattice. Conversely the lattice determines which pieces are null,
by rarity. But many other orders work as input for the *same*
construction. The claim concerns lower families used as input, with
no assertion that each is the entire null order of some valuation.

## A least generating lower σ-ideal

In a coframe $L$ let $H$ consist of the elements admitting countable
subcovers. Thus $h\in H$ if
$$
       h\le\bigvee S\quad\Longrightarrow\quad
       h\le\bigvee S_0\text{ for some countable } S_0\subseteq S .
$$
Assume these elements generate by joins from below. This holds in
the sublocale lattice of any countably based σ-frame. The order
$H$ need not be lower. For a paper example take the complete
chain $[0,\omega_1+1]$. Successors have finite subcovers and
generate. The top is a successor, while the cover of $\omega_1$
by smaller countable ordinals has no countable subcover. Write $H^\downarrow$ for its lower closure.

1. $H^\downarrow$ is the least lower σ-ideal with join top.
   Indeed countable joins of elements of $H$ still lie in $H$.
   In any lower σ-ideal with join top, each $h$ lies below a
   countable join of members, hence belongs.
2. **Every lower family $S\supseteq H$ presents $L$ by bounded-join
   ideals**, whether or not $S$ has countable joins. Restrict a
   bounded-join ideal $I$ to $H^\downarrow$. There it is the trace
   of some $A$, by [countable selection](NULL_RECONSTRUCTION.md).
   For each $x\in S$, the elements of $H$ below $x$ have join $x$
   bounded in $S$. Hence they decide $x\in I$. The full ideal is
   the trace of the same $A$.
3. An isomorphism $S\to S'$ of two such orders extends uniquely
   to the ambient coframes. Indeed it transports every bounded-join
   ideal and takes principal ideals to principal ideals. Uniqueness
   uses generation from below. Thus for families in the same $L$,
   the abstract isomorphism classes are exactly the orbits under
   $\operatorname{Aut}(L)$.

See [CountableCoverElements](../LocaleLean/Integration/CountableCoverElements.lean)
and [LowerPresentations](../LocaleLean/Integration/LowerPresentations.lean),
especially `presentation`, `extend_apply` and `orbit`.

## The construction on coins

Put $R=\mathcal P(\mathbb N)$. For $A\subseteq R$ we first construct
a region $W_A$. All these regions lie below a common
$W\in N_\omega$, the smallest level of the
[intersection hierarchy](OVERLAP_HIERARCHY.md). Their crucial property is

$$
       W_A\le h\vee W_B,\quad h\in H
                         \quad\Longrightarrow\quad A\subseteq B. \tag{1}
$$

It is important to allow the extra $h$. Simply embedding a power set
in the null order would give no control over what happens on adjoining
the compulsory ideal $H^\downarrow$.

### Unused coin coordinates

Use a pairing of naturals and disjoint blocks
$I_n=\{\langle n,j\rangle:j<n+2\}$. The event $E_n$ of all heads
in block $n$ has cost $2^{-n-2}$, of total sum $1/2$. Index the
**blocks** by columns, putting block $\langle i,j\rangle$ in column
$i$. Reserve column zero. Separately reserve the unused **bit
positions** $\langle 0,k+2\rangle$. They belong to no block.

Let $W$ be the meet of the open regions $O_v$ where $v$ contains
arbitrarily late $E_{\langle 0,j\rangle}$. This is null by the first
Borel–Cantelli bound. It contains no nonempty countable regular
intersection. Apply `avoid_sequence` from
[RegularThinning](../LocaleLean/Integration/RegularThinning.lean)
to any such intersection and the arbitrarily cheap reserved events.
It gives a $v$ of the required kind which fails to contain the
intersection.

For $s\in R$ select one column of each pair $2i+1,2i+2$ according
to $i\in s$. Let $u_s$ be the open union of all events in its
selected columns. Define
$$
 Z_s=W\wedge O_{u_s}^c\wedge\bigwedge_{t\ne s} O_{u_t},
 \qquad W_A=\bigvee_{s\in A} Z_s .
$$

### A separation that survives adding $h$

For $h\in H$ choose an open $v$ of cost at most $1/4$, unchanged
by any single flip inside any block, with $h\le O_v$. The zero case
is immediate. Otherwise use [countably many hit tests](../LocaleLean/Integration/CountableHitTests.lean)
for containment of $h$. For test $i$ choose a cylinder on the first
$i+3$ unused bits which meets that test. Such a cylinder exists by a
finite partition. The join of these cylinders has the desired cost,
contains $h$ and is fixed by every required flip.

The open $u_s\vee v$ has cost at most $3/4$. Its closed complement
has a nonzero least dense part $D_{u_s\vee v}$. This lies in $Z_s$.
Indeed the reserved column is unused by $s$, and for every $t\ne s$
a whole column selected by $t$ is unused by $s$. Any open containing
arbitrarily late events on unused blocks contains this least dense
part. For a basic prefix test, take such a block beyond the prefix.
The prefix and $u_s\vee v$ are both unchanged by its flips. If the
prefix restricted to all heads on that block lies under $u_s\vee v$,
flipping each bit and taking finite joins removes the restriction.
This proves the clear test.

In particular $Z_s\nleq h\vee O_{u_s}$, since the nonempty witness
is disjoint from both summands. If $s\in A\setminus B$, the single
open $O_{u_s}$ bounds **every** summand of $W_B$. This proves (1)
without distributing an intersection over an infinite join.

The formal proofs are `invariant_core_le` in
[BlockCodes](../LocaleLean/Integration/BlockCodes.lean),
`free_cover` in [FreeBits](../LocaleLean/Integration/FreeBits.lean)
and `universal_without`, `slice_resists` and `compare` in
[StableCodes](../LocaleLean/Integration/StableCodes.lean).

### Surviving countable unions of competitors

For each $F\subseteq R$ let $I_F\subseteq R$ consist of records
of a sequence of questions $x_n\in R$ together with the answers
$\{n:x_n\in F\}$. Such a record fits in one real by coding columns.
For every countable $\mathcal D\subseteq\mathcal P(R)$,
$$
            I_F\subseteq\bigcup_{G\in\mathcal D} I_G
                   \iff F\in\mathcal D.
$$
If $F$ is absent, ask each competitor a question on which it differs
from $F$. The resulting record for $F$ excludes the whole list.
See [CountableDecisions](../LocaleLean/Integration/CountableDecisions.lean).

For $\mathcal A\subseteq\mathcal P(R)$ take the least lower σ-ideal
containing $H$ and all $W_{I_F}$ for $F\in\mathcal A$. Explicitly its
members lie below some
$$
                  h\vee\bigvee_{F\in\mathcal D}W_{I_F}
       \quad(h\in H,\ \mathcal D\subseteq\mathcal A\text{ countable}).
$$
This ideal is contained in $N_\omega$. Equation (1) and the record
test show that $W_{I_F}$ belongs iff $F\in\mathcal A$. Hence this is
an order embedding of $\mathcal P(\mathcal P(R))$ into the families
ordered by inclusion. See [GeneratedFamilies](../LocaleLean/Integration/GeneratedFamilies.lean)
and `label_mem`, `systems` in
[ManyFamilies](../LocaleLean/Integration/ManyFamilies.lean).

## Passing to abstract orders

An ambient automorphism is determined by the images of countably
many bit tests. These images are complemented, hence have countable
codes. Consequently each abstract isomorphism class has size at most
$\mathfrak c$. Choose one representative per class. Each original
family is determined by its class and one automorphism taking it to
that representative. Cardinal multiplication now gives
$2^{2^{\mathfrak c}}$ distinct classes.

For the upper bound, fittedness represents a region by a set of
observable opens, each coded by a real. Thus all subsets of $L$
together have size at most $2^{2^{\mathfrak c}}$. The proof uses
classical choice and no continuum hypothesis. See `symmetry_codes`
in [NullMarks](../LocaleLean/Integration/NullMarks.lean),
`region_codes` in [NullSize](../LocaleLean/Integration/NullSize.lean)
and `distinct_subfamily`, `upper` in
[ManyFamilies](../LocaleLean/Integration/ManyFamilies.lean).
