# Recognizing diagrams of exact exceptions

Write $Q$ for the exact fair-coin exceptions, $s$ for the action of
[the bilateral shift](SHIFT_RECONSTRUCTION.md), and $M$ for the
[monoid read from $(Q,s)$](COPY_ACTIONS.md#how-to-read-the-monoid).
A diagram consists of the following data.

* A nonempty preorder $I$ in which every sequence has an upper bound.
* A function $t_{ij}\in M$ for every $i\le j$, with
  $t_{ii}=\mathrm{id}$ and $t_{ik}=t_{jk}\circ t_{ij}$.

**Every diagram is realizable on a cofinal family of measured
copies of the coin.** The realization can identify indices or add
comparisons. The precise test to get the entire preorder of copies
with all its arrows, up to isomorphism, is
$$
  \forall j\in I,\ \forall t\in M,\quad
    \exists!\,i\le j\quad t_{ij}=t .
$$
Call such a diagram full. Both the unrestricted and full versions
have Lean proofs. In a full diagram precomposition by $t$ is simply
the operation returning this unique $i$. This is the
[classification by actions](COPY_ACTIONS.md).

## Gluing logics

First take any diagram of σ-frame embeddings $f_{ij}:X_i\to X_j$
on such an $I$. Order the pairs $(i,x)$, $x\in X_i$, by
$$
  (i,x)\le(j,y)\iff
   f_{ik}(x)\le f_{jk}(y)\text{ at a common upper stage }k.
$$
Any one common upper stage works if one does. Take a common
refinement of the two stages and use order reflection. Identify pairs
with the same lower set. Each stage embeds in this order and every
sequence admits representatives at a single stage. Calculate binary
meets and countable joins there. To compare with any proposed bound,
go once more to a common upper stage. This proves the bound laws and
the σ-frame distributive law follows at a single stage.

This supplies the ambient object of the [directed union
theorem](DIRECTED_UNIONS.md), including its universal property.
Compatible laws glue uniquely and stagewise faithfulness gives
faithfulness by the same two-element argument. See
[DirectedDiagram](../LocaleLean/Integration/DirectedDiagram.lean),
[DiagramBounds](../LocaleLean/Integration/DiagramBounds.lean) and
[DiagramUnion](../LocaleLean/Integration/DiagramUnion.lean)
(`compare_at`, `system` and `faithful`).

## Decoding the arrows

Use $X_i=X$, the random coin logic. Every $t_{ij}$ comes from
exactly one measured σ-frame endomorphism $f_{ij}$ by
[MeasuredArrow](../LocaleLean/Integration/MeasuredArrow.lean).
Uniqueness gives both functor laws. The union with its glued price
now has measured copies $e_i$ with $e_j f_{ij}=e_i$. They cover every
countable family of observations at a common stage. By the
[copy theorem](COIN_COPIES.md#why-copies-cover) the union is regular,
pointless and faithfully measured. Every measured copy into it factors
through some $e_i$, by taking the images of a countable basis. All
the original arrows are the arrows between the corresponding copies.

Necessity of fullness for the entire diagram follows by taking the
copy $e_j\widehat t$ and using uniqueness of factorization. Conversely
suppose the diagram full.

1. Every copy below $e_j$ is $e_j\widehat t$ for some $t\in M$, so
   fullness and cofinality give surjectivity.
2. If two indices give the same copy, choose a common upper index $k$.
   The arrows into $k$ are equal by injectivity of $e_k$. Fullness
   gives equality of the indices.
3. If $e_i$ factors through $e_j$, use the resulting arrow into $j$.
   Fullness produces a predecessor of $j$ with the same copy as $i$.
   Injectivity makes it $i$, proving order reflection.

For a general diagram passage to all copies of the union therefore
gives a cofinal monotone map to a full diagram preserving every arrow.
See [CoinSystem](../LocaleLean/Integration/CoinSystem.lean),
[ExceptionDiagram](../LocaleLean/Integration/ExceptionDiagram.lean),
[FullDiagram](../LocaleLean/Integration/FullDiagram.lean) and
[DiagramRecognition](../LocaleLean/Integration/DiagramRecognition.lean)
(`listing`, `full_iff` and `completion`).

## Survival with a faithful law

The unrestricted [survival criterion](SURVIVAL.md) allows the target
to charge zero to a nonempty open. What if the target must be regular
and the law faithful? For a **measured** map from the coin the precise
condition is now the existence of a diagram and a node $i$ with
$$
   S=\{q\in Q:\ \forall j\ge i,\quad t_{ij}(q)\ne 0\}.
$$
With a countable target basis the condition becomes simply
$S=\{q:t(q)\ne0\}$ for some $t\in M$. The first criterion allows
any size, with the diagram and the logic in the same universe.

For necessity the map itself is a copy. The target must be pointless,
since a point would restrict to a coin point, and it has total price
one. Take all copies. A disappearing test disappears at a later
stage by [eventual comparison](DIRECTED_UNIONS.md). With a countable
basis there is a terminal copy. For sufficiency use the glued logic
and $e_i$, or the single endomorphism in the countable case.

See [FaithfulSurvival](../LocaleLean/Integration/FaithfulSurvival.lean)
(`faithful_iff` and `countable_iff`). The empty family is a useful
distinction. It is realized in the arbitrary-size case by the
Boolean measure algebra. In the countable case the inverse images
of the old nulls cover the target, so some exact test must survive.
