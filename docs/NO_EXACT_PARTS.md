# Two almost disjoint null orders determine every region

For the random fair-coin logic $X$, put $L=\mathcal S(X)$ in sublocale
inclusion order. Every order in the table includes the empty sublocale.
In the reconstruction column, $\mathcal B$ takes the lower families
closed under all existing joins, $\mathcal F_\sigma$ takes countably
complete filters in reverse inclusion, and $\mathcal I_\sigma$ takes
countably directed lower families in inclusion order. Countable
directedness includes the empty family.

| Input order | Size | Reconstruction of $L$ |
|---|---|---|
| $P$, all null pieces | $2^{\mathfrak c}$ | $\mathcal B(P)$ |
| $Q$, exactly isolable null pieces | $\mathfrak c$ | $\mathcal B(\mathcal F_\sigma(Q))$ |
| $T$, null pieces containing no nonempty exact piece | $2^{\mathfrak c}$ | $\mathcal B(T)$ |
| $K$, regions admitting countable subcovers by arbitrary regions | $\mathfrak c$ | $\mathcal I_\sigma(K)$ |

Here $\mathfrak c=2^{\aleph_0}$. **$K\subseteq T$ and $T\cap Q=\{0\}$.**
In particular the two continuum-sized orders $Q$ and $K$ have only
bottom in common. Either order determines every positive region and
every null region. Once an order has been selected, the construction
uses no membership labels, prices or relation to the other orders.

The first two rows are proved in [null reconstruction](NULL_RECONSTRUCTION.md)
and [exact reconstruction](EXACT_RECONSTRUCTION.md). The other two
are also checked in Lean. An exact piece is a null $G_\delta$, meaning a
countable meet of open sublocales. Every subpiece of a null region is
null, so a member of $T$ has no nonzero $G_\delta$ subregion at all.
Merely failing to be $G_\delta$ oneself is a weaker condition.

## The theorem for a mixed space

Let $X$ be countably based, with each open a countable join of clopens.
Let $\mu$ be a faithful finite σ-valuation. Write $T$ for all regions
containing no nonempty $G_\delta$. These are null, since every
complemented region is $G_\delta$ and a region is null exactly when
it contains no nonempty complemented region. Then

$$
 \bigvee T=\bigvee P,\qquad
 \mathcal B(T)\simeq[0,\bigvee P]\simeq\mathcal B(P).
$$

The isomorphism from the interval takes $A$ to the members of $T$ below
$A$. This handles atoms as well. The [atomic obstruction](NULL_SELECTION.md)
is unchanged when we discard every null piece containing a nonempty exact
piece. If null pieces detect nonemptiness, the interval is the whole
lattice. In particular this holds on fair coins.

Two ingredients matter. The [boundary theorem](BOUNDARY_RECONSTRUCTION.md)
shows that the two joins are equal. The next argument shows that **a
countable join of members of $T$ stays in $T$**. Lower closure is
immediate. The [general bounded-join theorem](NULL_RECONSTRUCTION.md#the-order-theorem-and-its-universal-property)
then applies.

## Avoiding a countable family

Given $T_i\in T$ and a nonzero $G=\bigwedge_n O(U_n)$, a single open
$w$ satisfies

$$
  T_i\le O(w)\quad\text{for every }i,\qquad G\nleq O(w).
$$

Write $O(v)$ for the open region and $C(v)$ for its closed complement.
Call $v$ good if for every $n$ and every open $a$,

$$a\wedge U_n\le v\ \Longrightarrow\ a\le v.$$

Equivalently each $U_n$ is dense on $C(v)$. The smallest dense part
$D_v$ of $C(v)$ is then below $G$. The greatest open killed by $G$
is a proper good open. Such greatest opens exist because every
σ-ideal of the logic is principal.

### Shrinking one neighbourhood

Suppose $v$ is good, $v\le k$, and $T_i\le O(k)$. We can find a
**good** $u$ with $v\le u\le k$ and $T_i\le O(u)$.

Take increasing clopens $c_j$ with join $k$ and a basis $b_j$.
Set $Y=G\wedge C(v)$. Whenever $b_j\nleq k$, the test

$$Y_j=Y\wedge O(b_j\wedge c_j^c)$$

is a nonzero $G_\delta$. Indeed $b_j\wedge c_j^c\nleq v$, so it
meets $D_v\le Y$. Here $c_j^c$ is the complement **in the logic**.
Since $Y_j\nleq T_i$, fittedness gives $z_j$ with $T_i\le O(z_j)$
and $Y_j\nleq O(z_j)$. Take $z_j=k$ in the other cases. Put

$$w=\bigvee_j\left(c_j\wedge\bigwedge_{\ell<j}z_\ell\right).$$

We have $T_i\le O(w)$. This uses the valid distribution of restriction
over a countable join of **opens**. Also $w\le z_j\vee c_j$ for every
$j$. Thus none of the required $Y_j$ is swallowed by $O(w)$.

Take $u$ to be the largest open killed by $Y\wedge C(w)$. It contains
$v$ and $w$, and is good since this sublocale lies in every $O(U_n)$.
If $u\nleq k$, choose $b_j\le u$ with $b_j\nleq k$. The definition
of $u$ gives $Y_j\le O(w)$, a contradiction. This step controls
the cost of restoring density after shrinking the neighbourhood.

### Preserving density at the limit

From any good $v$ and real bound $r>\mu(v)$ we can meet the next
requirement at cost strictly less than $r$. Choose an open above
$T_i$ of cost less than $r-\mu(v)$, join it with $v$ and apply the
shrinking lemma.

Start with the proper good open above and budget $\mu(1)$. Keep increasing
good opens $v_i$ and strictly decreasing real budgets exceeding their
costs. Enumerate the demands $a=b_j\wedge U_n$. At stage $i$, if its
demand $a$ is still outside $v_i$, choose the next budget strictly
below $\mu(v_i\vee a)$ as well. Faithfulness gives room. Meet the
$i$th neighbourhood requirement within this budget.

The countable join $w$ of the stages has cost bounded by every budget
by continuity from below, and is proper. If $b_j\wedge U_n\le w$, the
budget argument forces this inequality already at the stage when it
was tested. Goodness at that stage gives $b_j\le w$. The basis now
gives goodness of $w$. The nonempty $D_w$ lies in $G\wedge C(w)$,
proving the assertion. The proof never distributes a meet across
the join of the $T_i$.

## The smaller order of elements admitting countable subcovers

In any complete lattice let $K$ consist of those $k$ for which
$k\le\bigvee S$ implies $k\le\bigvee S_0$ for some countable
$S_0\subseteq S$. It is closed under countable joins. Whenever it
generates by joins, the maps

$$ A\longmapsto\{k\in K:k\le A\},\qquad I\longmapsto\bigvee I $$

identify the lattice with $\mathcal I_\sigma(K)$. For the second
composite, a countable subcover of $k$ from $I$ has an upper bound
in $I$. This is the familiar ideal-completion argument in the
opposite orientation to the [filter construction](EXACT_RECONSTRUCTION.md).
It applies to any σ-frame carrying a faithful law and to any
countably based σ-frame.

Every countably closed lower family covering top contains $K$. Its
smallest possible choice is therefore the lower closure of $K$.
Apply this to $T$ on the coin lattice. In particular, even an exact
exception lying **below** a member of $K$ must be empty.

On coins each $k$ is a countable join of principal clear regions.
Coding opens by subsets of the naturals bounds $|K|$ by $\mathfrak c$.
The [block construction](EXACT_RECONSTRUCTION.md#how-much-information-is-compressed)
gives pairs $(D_s,V_s)$ indexed by reals with $D_s\nleq V_s$ and
$D_s\le V_t$ whenever $s\ne t$. A single monotone reading in a chain
can witness at most one diagonal failure. Thus **any** family of
monotone chain-valued readings reflecting the order of $L$ needs at
least $\mathfrak c$ coordinates. The tests $k\le A$ achieve this.
The bound concerns order-reflecting readings, without a restriction
on the cardinalities of their chains. The size of $T$ follows from the
full powerset of reals already embedded below one of its members.

## Lean references

* [NoExactPart](../LocaleLean/Integration/NoExactPart.lean) proves
  `diagonal_neighbourhood` and `NoGDeltaPart.shrink`.
* [ClopenThinning](../LocaleLean/Integration/ClopenThinning.lean) proves
  `Thinning.meet_demands`. [NoExactJoins](../LocaleLean/Integration/NoExactJoins.lean)
  proves `NoGDeltaPart.avoid` and `withoutExact_closed`.
* [NoExactReconstruction](../LocaleLean/Integration/NoExactReconstruction.lean)
  proves `FiniteLaw.withoutExact_join`, `withoutExactInterval`,
  `withoutExactIso` and `CantorSpace.NullPieces.fromNoExact`.
* [CountableCoverElements](../LocaleLean/Integration/CountableCoverElements.lean)
  gives `GeneratedByCountableSubcovers.recover` and the minimality
  argument. [CoinCoverElements](../LocaleLean/Integration/CoinCoverElements.lean)
  gives `fromCovers`, `exact_below_cover`, `cover_size`,
  `noExact_size` and `separating_lower`.
