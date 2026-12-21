# What an open on one layer forces on another

Keeping a region lattice fixed, we can distinguish four situations.

| Proposed observable family | Fitted | All original prices recovered | Exactly the original nulls recovered |
|---|:---:|:---:|:---:|
| Separated copies | Yes | Yes | Yes |
| Implication on a nonempty rare region | No | Yes | Yes |
| Implication everywhere | No | No | Yes |
| Ordinal sum | No | No | No |

Every row can use the same lattice $L$ of random-coin regions, with
the same reference prices. Every logic has a faithful probability
law obtained by restriction and no points. In the last row **the
abstract null order is still isomorphic to the coin null order**.
There is no identification with the original nulls respecting the
inclusion in the region lattice. The join of the new nulls is proper.

These are examples for the [general recognition tests](ALL_LOGICS.md).
All four rows have Lean proofs. No priority claim is intended.

## Any rule between two layers

Let $X,Y$ be σ-frames. Call $T\subseteq X\times Y$ a rule if it
contains all $(a,1),(0,b)$ and is closed under binary meets, binary
joins and countable joins taken coordinatewise. Write $W_T$ for this
σ-frame. A consequence is weakening. If $aTb$, $c\le a$ and
$b\le d$, then $cTd$.

Every rule gives a canonical identification

$$
 \mathcal S(W_T)\simeq \mathcal S(X)\times\mathcal S(Y),
 \qquad O_{(a,b)}\longmapsto (O_a,O_b).
$$

A pair of congruences gives coordinatewise equivalence. To recover the
two components from a congruence on $W_T$, test pairs of the form
$(a,1)$ and pairs of the form $(0,b)$. Indeed, for $s=(0,1)$ these
are the results of joining and meeting with $s$. In the distributive
quotient lattice, equality after joining with $s$ and equality after
meeting with $s$ imply equality. This proves the inverse identity.
See [LayerRule.lean](../LocaleLean/SigmaSublocale/LayerRule.lean),
`regions` and `regions_open`. The [filter examples](REGULAR_PRESENTATIONS.md)
use the same product theorem with a countable set of rows for $Y$.

## A classification inside the product

Take $X=Y$. For any sublocale $R$ define the rule

$$aT_R b\quad\Longleftrightarrow\quad R\wedge O_a\le O_b.$$

This is implication on the region $R$. It is a preorder. Conversely
every rule which is a preorder arises in this way from exactly one
region. Define $a\equiv b$ by $aTb$ and $bTa$. It is a σ-congruence.
In this quotient $a$ lies below $b$ precisely when $a\equiv a\wedge b$,
which by the rule laws is equivalent to $aTb$.

The correspondence reverses order. The allowed observable pairs for
$R$ are included in those for $R'$ iff $R'\le R$. Thus the entire
opposite sublocale lattice occurs as a collection of distinct families
in a single region lattice. This is a classification of **families in
fixed coordinates**, without identifying abstractly isomorphic logics.

See `through_order` and `preorder_iff` in
[LayerRelations.lean](../LocaleLean/SigmaSublocale/LayerRelations.lean)
and `through_family` in [LayerCoin.lean](../LocaleLean/Integration/LayerCoin.lean).

## Compute the fitted hull once

Assume $X,Y$ are fitted. Define

$$
 K_T(A)=\bigwedge\{O_b:\exists a,\ A\le O_a,\ aTb\}.
$$

These are the second-layer observations forced by covering the first
layer at $A$. In the product coordinates the meet of all observable
neighborhoods of $(A,B)$ is exactly

$$H_T(A,B)=(A,B\vee K_T(A)).$$

The lower bound follows from the definition. Tests $(a,1)$ give the
upper bound on the first coordinate. For any $aTb$ as above and any
$O_v\ge B$, the pair $(a,b\vee v)$ covers $(A,B)$. Take the meet first
over $v$ and then over the allowed $b$. The coframe law and fittedness
give the second upper bound. Fittedness of $W_T$ is therefore equivalent
to $K_T(1)=0$.

For the implication rules $K_{T_R}(A)=A\wedge R$. One inequality is
immediate. The pairs $(1,b)$ for $O_b\ge R$ give the bound by $R$.
The pairs $(a,a)$ for $O_a\ge A$ give the bound by $A$.
See [LayerHull.lean](../LocaleLean/Integration/LayerHull.lean).

## Price and nullity

Suppose the product lattice has a reference presentation by a fitted
logic carrying a faithful finite law, and write $p$ for its outer prices.
Random coins have this property because each nontrivial complemented
split gives [two copies](COIN_LOGIC.md#which-regions-carry-copies-of-the-whole).
There is no need to assume that the layers have equal weight.

Restrict $p$ to the paired tests. The outer price is then
$p(A,B\vee K_T(A))$. Rarity in a product is coordinatewise. Thus

* all nulls are recovered iff $K_T$ sends rare elements to rare elements,
* all prices are recovered iff $K_T(1)$ is rare.

For the second assertion test $(1,0)$ for necessity and use modularity
and $K_T(A)\le K_T(1)$ for sufficiency. These equivalences are
`LayerRule.nulls_iff` and `LayerRule.prices_iff` in
[LayerPrices.lean](../LocaleLean/Integration/LayerPrices.lean).

For $T_R$ the first test is automatic and the second says exactly that
$R$ is null. Fittedness says $R=0$. Set $R$ to the smallest dense
sublocale of the random coins for a nonfitted presentation recovering
all prices, including all other finite prices by the general theorem.
Set $R=1$ for a countably based example recovering nullity and failing
the ordinary price test. Here $aTb$ just means $a\le b$. The pairs
$(b_i,b_i),(0,b_i)$ from a countable basis are a basis.

## Same two orders, different inclusion

For the **ordinal sum** require either $a=0$ or $b=1$. The forced
part for every nonzero $A$ is the whole second layer. The open pairs
$(b_i,1),(0,b_i)$ give a countable basis. For the restricted law

$$
  (A,B)\text{ is null}\quad\Longleftrightarrow\quad
  A=0\quad\text{and}\quad B\text{ is rare}.
$$

Thus the new null order is isomorphic to $P$ by $p\mapsto(0,p)$,
and the new region order is isomorphic to $L$. Inside that order
the join of all null pieces is $(0,1)$. Two regions give the same
null trace exactly when their second coordinates agree. A correct
abstract completion can coexist with loss of an entire coordinate
in the canonical trace. The fitting hypothesis in the countably based
atom criterion cannot simply be discarded.

See `chain_zero`, `chain_join`, `chain_not_detected`, `ordinalPieces`,
`through_nulls`, `through_prices_iff` and `nonfitted_prices` in
[LayerCoin.lean](../LocaleLean/Integration/LayerCoin.lean).
