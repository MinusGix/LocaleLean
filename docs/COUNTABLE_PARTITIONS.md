# Countable zero pieces and the missing partition

Suppose the order of zeros is the countable subsets of a set $D$, and
the positive mass is carried by a nonempty finite or countable family
of distinct point laws. For a fitted σ-frame there is an exact description
of all possible region lattices. **The extra datum is a partition of
$D$ indexed by the charged points, allowing empty blocks, up to moving
countably many old points.** Every such assignment occurs on a Boolean
σ-frame.

Here we use strictly positive weights summing to one. The statements
about the order apply directly whenever the zeros are precisely the
regions missing all the specified points. Lean treats the family of
points directly, and also verifies this link to prices for the fair
midpoint and a countable geometric mixture. For other positive weights
the same link follows on paper by summing the positive multiples of
the point prices. Fittedness makes ordinary and Boolean prices agree.

## The classification

Let $E$ index the charged points, $u:D\to E$ give an assignment and
$C_i=u^{-1}\{i\}$. Use inclusion on both coordinates. The full order is

$$
 \boxed{
 L_u=\{(S,T)\in\mathcal P(D)\times\mathcal P(E)\mid
              i\notin T\ \Longrightarrow\ S\cap C_i\text{ countable}\}.}
$$

The price is the weight of $T$. The zeros are exactly $(S,\varnothing)$
with $S$ countable. An uncountable part of a block forces its label.
Equivalently these are closed sets in a disjoint union of spaces, one
per block. In each, the old points are isolated and a neighborhood of
the added point contains all but countably many old points of the block.

### Necessity

1. Every ideal of the countable subsets closed under bounded joins is
   exactly the collection of countable subsets of some $S\subseteq D$.
   Use the union of the ideal and recover each countable subset by its
   singletons. This identifies $\mathcal B(P)$ with the powerset of $D$,
   carrying principal ideals to countable sets.
2. Every nonempty region contains a point. If it contains no charged
   point, it is an old piece, hence contains the atom of some singleton.
   The [independence condition](MISSING_ATOMS.md#when-one-mark-per-atom-is-enough)
   now follows from fittedness and countability of the charged points.
3. The ideal marks for the charged points become subsets $C_i$ of $D$.
   The principal-intersection condition is exactly the displayed
   countability rule.
4. Distinct $C_i,C_j$ have countable intersection. Apply the rule to
   the complemented region singling out $i$. The set outside their
   union is countable too, since that set with no labels is permitted
   and hence is an old piece. All pairwise overlaps and this leftover
   set have countable union. Reassigning these elements yields an
   actual partition and preserves the displayed order.

See [SmallIdeals](../LocaleLean/Integration/SmallIdeals.lean), `ideals`
and `mod_iff`, [CountableCoordinates](../LocaleLean/Integration/CountableCoordinates.lean),
`possible`, [CountableLabels](../LocaleLean/Integration/CountableLabels.lean),
`classification`, and [CountableClassification](../LocaleLean/Integration/CountableClassification.lean),
`atomic`, `classify` and `mixture`.

### Sufficiency and the Boolean observable family

Take the σ-algebra of subsets $U$ of $D\sqcup E$ satisfying
$$
    x\in U\quad\Longleftrightarrow\quad u(x)\in U
       \qquad\text{for all but countably many }x\in D.
$$

Its test for label $i$ consists of $C_i$ and $i$. Evaluation at each
label is a point. Each region missing all the labels lies in one open
missing all of them, by
[the Boolean envelope theorem](../LocaleLean/Integration/CountableBooleanPoints.lean).
That open is a countable subset of $D$. Below it every region is the union
of the singletons it contains. Here the distribution step is justified
because the countable cover is by **opens**. This identifies its zero
order, and the label tests give exactly $C_i$ as their marks. The proof
of the formula for $L_u$ now runs in reverse.

This construction also specifies the unique Boolean observable family
on a region lattice admitting such a presentation. In any Boolean
σ-frame each region is generalized closed. Its being complemented is
equivalent to the defining σ-ideal being principal, hence to the region
being open. Even the order of null pieces alone identifies the null
opens. They are the pieces having a relative complement in every
larger null piece. To see the converse, enclose the piece in a null
open, take a relative complement there and add the complement of that
open. This gives a complement in the whole lattice.

See [PartitionEvents](../LocaleLean/Integration/PartitionEvents.lean),
[PartitionRealization](../LocaleLean/Integration/PartitionRealization.lean),
`zero_iff`, `assigned` and `regions`, and
[BooleanPieces](../LocaleLean/Integration/BooleanPieces.lean),
`boolean_open` and `recoverNullOpens`.
The uniqueness assertion concerns Boolean presentations. Other
presentations of the same region order can have different opens.

## Three levels of identification

* **Keep the old points and labels fixed.** Two assignments give the
  same realization iff they differ on a countable set. One implication
  is immediate from the formula. The other follows from the
  [bounded-change test](MISSING_ATOMS.md#the-exact-equivalence-on-the-marks)
  on the labels, or by comparing the clopen tests for each label.
* **Give a bijection of old points and a bijection of labels.** They
  extend iff the assignment commutes off a countable set. The action
  on the two coordinates is then forced. Every isomorphism of zero
  orders acts by a bijection of old points, since singleton atoms
  distinguish the countable subsets.
* **Erase all labels.** If every block is uncountable, the old atoms
  are exactly the complemented atoms and the added ones exactly the
  uncomplemented atoms. The same bijection criterion is therefore
  necessary for an unmarked lattice isomorphism. Its existence is
  equivalent to equality of the **multisets of block cardinalities**.
  Countable changes preserve uncountable cardinalities. In the other
  direction assemble a bijection from bijections of paired blocks.

A countable block makes its added point isolated. In particular the
zeros join to top iff **all** blocks are uncountable. This last
assertion concerns a single join, whereas generation of every region
by its zero parts is impossible in the presence of a positive atom.

Lean checks these assertions in
[PartitionAtoms](../LocaleLean/Integration/PartitionAtoms.lean)
(`new_clopen` and `cover_iff`),
[BlockPermutations](../LocaleLean/Integration/BlockPermutations.lean)
(`move` and `move_pieces`),
[PartitionIsomorphisms](../LocaleLean/Integration/PartitionIsomorphisms.lean)
(`agrees` and `isomorphic_iff`) and
[PartitionCardinals](../LocaleLean/Integration/PartitionCardinals.lean)
(`cardinal_iff`).

## Two equally weighted points

First take two disjoint uncountable sets. Give one point to each, and
then compare this with assigning all old points to the first and
leaving an empty second block. The zero orders agree. The first lattice
has two uncomplemented atoms, the second has one. The zeros join to
top only in the first. The direct disjoint-sum proof is in
[CountablePieces](../LocaleLean/Integration/CountablePieces.lean),
[CountableSums](../LocaleLean/Integration/CountableSums.lean),
[TwoPointFailure](../LocaleLean/Integration/TwoPointFailure.lean)
and [TwoExtremeLaws](../LocaleLean/Integration/TwoExtremeLaws.lean).

Now fix an uncountable cardinal $\kappa$. Give half the mass to each
of the added points for blocks of sizes $\kappa,\lambda$ with
$\aleph_0<\lambda\le\kappa$. All these examples have

* the countable subsets of $\kappa$ as their ordinary and Boolean zero order,
* a join of all zeros equal to top,
* exactly two positive atoms, both uncomplemented, of mass $1/2$,
* Boolean observable logics and hence fitted presentations.

The full lattices are isomorphic iff $\lambda$ agrees. For example
take $\kappa=2^{\mathfrak c}$ and compare $\lambda=\mathfrak c$
with $\lambda=\kappa$. Cantor's theorem suffices, with no continuum
hypothesis. See [PartitionPrices](../LocaleLean/Integration/PartitionPrices.lean)
and [CoveredTwins](../LocaleLean/Integration/CoveredTwins.lean),
`same`, `types` and `concrete`.

For an obstruction even when **every** region is the join of its
null parts see [the almost-open examples](NULL_COUNTEREXAMPLE.md).
