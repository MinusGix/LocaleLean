# Large measured logics from a single order of exceptions

Let $X$ be the random fair-coin σ-frame, $m$ its law, and $Q$ its
[order of exact exceptions](EXACT_RECONSTRUCTION.md). A **copy** in
$(Y,\nu)$ is a σ-frame homomorphism $j:X\to Y$ with $\nu j=m$.
It automatically reflects order, by faithfulness of $m$ applied to
$u\wedge v\le u$. Keep its choice of coordinates. Two copies with
the same range can have different labels.

**Representation theorem.** The following are equivalent.

* $Y$ is regular, has no points and carries $\nu$ as a faithful
  probability σ-valuation.
* Every countable list of elements of $Y$ is in the range of one copy.

In the latter case every countable family of copies is contained in
a further copy. A copy onto $Y$ exists iff $Y$ has a countable basis.
This extends the [countable classification](COIN_LOGIC.md) to a
statement about embedded sublogics of arbitrarily large logics.

**Reconstruction theorem.** Form the preorder $I$ of all copies by
range inclusion. For $i\le j$ retain only the action $t_{ij}:Q\to Q$
of the transition on exact exceptions. Use the **same abstract order**
$Q$ for all the arrows. From these data one can recover

* the entire region lattice of $Y$ and its order of null pieces,
  including which regions are null or exact null,
* the observable σ-frame as a distinguished subset of the lattice,
* the reference probability, including its outer value on every region.

No open or price labels are needed on $Q$. The data are richer than
the global null order. The choices of *which* measured embeddings are
present encode the reference law. The construction does not identify
a reference probability from a bare order. In the
[Boolean example](DETECTION_THRESHOLD.md) the global null order
has only one element.

All displayed constructions below have Lean proofs. Conversely one can
[recognize diagrams](DIAGRAM_RECOGNITION.md) by a condition on incoming
arrows. The [equivalent description by monoid actions](COPY_ACTIONS.md)
also recovers all measured homomorphisms.

## Why copies cover

Use that in a regular σ-frame carrying a faithful finite law, every
open is a countable join of clopens. Given a countably based source,
choose a countable clopen basis. In the target collect the clopens
needed for the prescribed observations. Run the same alternating
refinement of finite clopen partitions as in the countable
classification. Pointlessness and faithfulness allow the matching
cuts of each specified price. The two sides have equal total price.

This time only the *source* list needs to be a basis. Matching
countable unions of corresponding cells gives a relation that reflects
and preserves order, hence is a function on the entire source.
It preserves countable joins by flattening double sequences.
For binary meets its value lies below the meet of the values.
Modularity and the equality for binary joins give equality of prices,
so target faithfulness gives equality of the elements. The backward
steps put all the specified target tests in the image.

Conversely, put any ordered pair of target opens in one copy to check
faithfulness. Read the unit price in any copy. Images of clopens remain
clopen, which supplies regularity. A point would restrict to a point
of the random coin logic. For a common refinement of countably many
copies collect just the images of a countable basis from each copy.

See [MeasuredEmbeddings.lean](../LocaleLean/Integration/MeasuredEmbeddings.lean)
(`ClopenCuts.embedding`), [CoinCopies.lean](../LocaleLean/Integration/CoinCopies.lean)
and [DirectedCoins.lean](../LocaleLean/Integration/DirectedCoins.lean)
(`CoinCopy.covers_iff`, `Covers.upper` and `Covers.terminal_iff`).

## The two directions of reconstruction

Write $e_i:X\to Y$ for the inclusions and $f_{ij}:X\to X$ for the
unique maps with $e_jf_{ij}=e_i$. An arrow $t_{ij}$ is restriction of
the region pullback $f_{ij}^*$ to $Q$. It can identify exceptions.

1. **Global exact exceptions.** Compare pairs $(i,p)$ by
   $$
     (i,p)\preceq(j,q)\iff
       \exists k\ge i,j,\quad t_{ik}(p)\le t_{jk}(q).
   $$
   Identify mutually comparable pairs in both directions, giving an
   order $R$. The class of $(i,p)$ represents $e_i^*p$.
   The [general union theorem](DIRECTED_UNIONS.md) proves surjectivity
   and reflection of order, including when the arrows have kernels.
2. **All global nulls.** Take $\mathcal F_\sigma(R)$, the upper sets
   in $R$ closed under countable refinement, ordered by reverse
   inclusion. Regularity supplies fittedness. The intrinsic
   [filter construction](EXACT_RECONSTRUCTION.md) now applies.
3. **All global regions.** Complete **at each node first**, putting
   $W=\mathcal B(\mathcal F_\sigma(Q))$. Write $[p]$ for the principal
   ideal of the principal upper filter of $p$. Extend the arrow $t$ by
   $$
     T_t(D)=\bigvee_{F\in D}\bigwedge_{p\in F}[t(p)].
   $$
   This formula is valid by local coverage of the target by images
   of nulls and preservation of meets, as in [null maps](NULL_MAPS.md).
   It uses no general preservation of joins by a coframe map.
   Put $T_{ij}=T_{t_{ij}}$. Form the following order, with coordinatewise
   comparisons.
   $$
     H=\{B\in W^I:\ \forall i\le j,\ \forall D\in W,\quad
        B_i\le D\iff B_j\le T_{ij}(D)\}.
   $$
   A region $A$ is represented by the family of its direct images
   $e_{i!}A$. These are left adjoints to pullback. The formula uses
   only the transition maps and the order of $W$.

Under the third correspondence $A$ is null precisely when some
$B_i\le[p]$. The filter from step 2 consists of **all** classes
$(i,p)$ satisfying that comparison. The region $A$ is an exact null
iff for some $i,p$ its family is the greatest member of $H$ with
$i$-coordinate below $[p]$. Thus the diagrams recover the inclusions
of these orders too.

The order of completion and passage to a limit matters. For the
Boolean coin algebra $R$ is a singleton and $H$ is nontrivial.
In fact any countable family of null pieces at arbitrary nodes
becomes empty simultaneously at some refinement. A consequence for
the original coin logic is that **one price-preserving σ-frame
self-embedding can remove any specified countable list of null
pieces by pullback**. This cannot extend to the list of all null
pieces, by the local coverage theorem.

Lean sources include [ExactCompletion.lean](../LocaleLean/Integration/ExactCompletion.lean),
[CoinDiagram.lean](../LocaleLean/Integration/CoinDiagram.lean),
[CoinDiagramMarks.lean](../LocaleLean/Integration/CoinDiagramMarks.lean)
and [RefinementCollapse.lean](../LocaleLean/Integration/RefinementCollapse.lean).

## Recovering the missing labels

Collect all $T_{ij}$ as a single set of endomorphisms of $W$.
This set is precisely the action of **every** price-preserving coin
endomorphism. For any such $f$, fix a copy $e_j$ and use $e_j f$ as
another copy $e_i$. Their transition is $f$.

By [reconstruction from symmetries](MOTION_RECONSTRUCTION.md) the
countable joins of moved parts of involutions in this set recover the
standard opens $S\subseteq W$. The unique invariant probability
σ-valuation on $W$ for those involutions gives the stage price $r$.
No extra continuity on filtered families is imposed. The formulas
for the global labels are now simple.

* A family $B\in H$ is observable iff for some $i$ and $u\in S$ it
  is the greatest $C\in H$ with $C_i\le u$. It represents $O_{e_i u}$,
  identifying $u$ with its corresponding open of $X$.
* Its outer price is $\min_i r(B_i)$. The minimum is attained, and
  all sufficiently refined coordinates have this value.

See [UnmarkedCoinDiagram.lean](../LocaleLean/Integration/UnmarkedCoinDiagram.lean),
`all_transitions`, `Covers.opens`, `Covers.unique_price`,
`Covers.global_open` and `Covers.global_price`.

**Scope of the data.** If one retains a smaller cofinal set of nodes,
the two limit constructions still work. The argument recovering the
labels uses all reparametrizations. For example, for $Y=X$ one can
retain only the identity copy. Its single arrow is the identity.
The [ambiguity of the bare order](OBSERVABLE_RECOGNITION.md) returns.
Giving just the [bilateral shift](SHIFT_RECONSTRUCTION.md) as a common
mark on $Q$ suffices to recover the labels even in this case.
Allowing unrelated changes of coordinates at each node, with no
common identification of their copies of $Q$, would also change the
question.
