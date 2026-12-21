# Observable opens and prices from symmetries

Take the abstract order $Q$ of exact coin exceptions. The two
[order completions](EXACT_RECONSTRUCTION.md) give the lattice $L$ of
all regions. Neither the observable opens nor the reference probability
are canonical in this order. Even fixing all prices leaves
[continuum many observable families](OBSERVABLE_RECOGNITION.md).

Here is a different sort of additional structure. Retain as a set of
permutations of $Q$ the involutions coming from price-preserving
automorphisms of the observable coin logic. **These permutations
select both the opens and the probability uniquely.** No individual
open, piece, or value has to be labeled. One can also supply the
larger set of price-preserving endomorphisms on $Q$ and use the
induced involutions. This is exactly the information available from
[the full diagram of measured copies](COIN_COPIES.md).

## Order tests

Extend the specified actions to $L$. For a permutation preserving and
reflecting order, simply transport filters and ideals by direct image.
For general allowed maps use
[the meet and join formula](COIN_COPIES.md#the-two-directions-of-reconstruction).

For $F:L\to L$ write $M(F)=D$ if $D$ has a complement $C$ with
$$
 A\le C\quad\Longleftrightarrow\quad
 \forall Z\in L,\quad A\wedge F(Z)=A\wedge Z.
$$
Thus $C$ is the largest region on which $F$ acts identically. Its
complement is the **moved part**. This uses local equality for all
tests. Merely checking $F(A)=A$ would include the whole space for
every automorphism.

* The observable opens are exactly the countable joins of moved parts
  of the allowed involutions.
* The outer price on the whole lattice is the unique probability
  σ-valuation on $L$ invariant under those involutions. There is no
  assumption of cocontinuity or prior marking of an open basis.

These tests select one family and one law. They allow a change of
names within the family.

## Why moved parts are open

For a general pair $f,g:X\to Y$ of σ-frame homomorphisms with $X$
regular, the region on which their pullbacks agree locally is
$$
 E=\bigwedge_{a\wedge b=0} C_{f(a)\wedge g(b)},
$$
where $C_u$ is the closed complement of $O_u$. Agreement implies
these disjointness constraints. Conversely suppose $A\le E$.
For $a$ rather below $x$, take $b$ with $a\wedge b=0$ and
$x\vee b=1$. The constraints force
$A\wedge O_{f(a)}\le O_{g(x)}$. Write $x$ as a countable join of
such $a$ and use the local join law for opens. Interchange $f,g$
to obtain equality of all open restrictions. Fittedness of $X$
and the direct image adjunction give equality on every region.
When every σ-ideal of $Y$ is principal, $E$ is closed, so the
disagreement region is open. Apply this to the identity and one
coin endomorphism.

Conversely take a finite prefix $w$ of length $n$. Toggle coordinate
$n$ precisely on the clopen region for $w$, using zero-based numbering.
This is a price-preserving involution of the logic. On the complement
it is the identity. On the chosen clopen it exchanges a test with its
complement, so local agreement there forces emptiness. The moved part
is exactly the prefix region. Countable joins of these regions give
all opens. The identity supplies the empty moved part.

If the control is merely *closed*, the same switch still gives an
involution of the region lattice with that closed moved part.
This explains the importance of the specified class of actions.
For instance a nonopen closed control can give a price-preserving
symmetry which fails to preserve the logic.

## Why the law is forced

The allowed involutions include the individual finite sets of bit
flips. For each $n$ they act transitively on the length-$n$ prefixes.
The restriction of an invariant probability on $L$ to opens therefore
gives the same value to every cell in a finite partition of size $2^n$.
The sum is one. At each finite stage this determines the price of
all observations decided by that stage. Every open is an increasing
join of such observations, so σ-continuity determines its value.

Finally the fair law is faithful. Any σ-valuation on $L$ extending
a faithful finite law is unique, and in this fitted case the outer
valuation gives an extension. See
[the extension theorem](COUNTABLE_EXTENSION.md). Conversely every
allowed action preserves all these prices, by transport along its
coframe map.

## Lean sources

* [DisagreementRegion.lean](../LocaleLean/Integration/DisagreementRegion.lean)
  defines `Order.Disagreement` and proves `equalizer_iff` and
  `disagreement_open` for the general pair of maps.
* [CoinMotion.lean](../LocaleLean/Integration/CoinMotion.lean)
  and [MotionOpens.lean](../LocaleLean/Integration/MotionOpens.lean)
  compute the moved parts and prove `motion_opens`.
* [InvariantCoin.lean](../LocaleLean/Integration/InvariantCoin.lean)
  proves `ObservationFiltration.ext_cells`, `flip_invariant` and
  `FairMotion.price`.
* [MotionPrice.lean](../LocaleLean/Integration/MotionPrice.lean)
  transports both tests across an arbitrary model of the lattice.
  [UnmarkedCoinDiagram.lean](../LocaleLean/Integration/UnmarkedCoinDiagram.lean)
  applies them after extending the exact-exception arrows.
