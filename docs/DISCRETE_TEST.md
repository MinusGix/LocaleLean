# A single discrete test for reconstruction

Let $X$ be any σ-frame. Write $D_X$ for its probabilities with
midpoint mixing, $B_X$ for the [Boolean algebra of probability
bands](MIXTURE_BANDS.md) and $L_X$ for the region lattice. Mark in
$B_X$ the subset $M_X$ of certainty faces of complemented regions,
as in [marked faces](MARKED_FACES.md). No names are given for the
elements of this subset. No basis, fittedness, single reference
law or extension hypothesis is required for the following equivalence.

**The following four assertions are equivalent.**

1. The trace formula below recovers $L_X$ from $(B_X,M_X)$.
2. The probabilities distinguish the observable opens and every
   nonempty gap of a partition sum carries a probability.
3. Every function $D_X\to D_{\mathbb N}$ passing the three
   [marked face tests](MARKED_FACES.md#the-map-theorem) comes from
   a unique coframe map $L_{\mathbb N}\to L_X$.
4. The same holds with **any** σ-frame $Y$ in place of the opens
   of discrete $\mathbb N$.

The tests in (3) and (4) are midpoint preservation, marked inverse
images of marks, and preservation of their orthogonal complements
by inverse image. A coframe map preserves arbitrary meets and
finite joins. Its action on laws is by transport of Boolean prices.

## The construction on abstract data

In a complete Boolean algebra $B$ with marked subset $M$, take the
lower subsets $I$ **of $M$** containing zero with this rule.

> For a disjoint sequence $u_i\in I$, if
> $\bigvee_{i\in S}u_i\in M$ for every $S\subseteq\mathbb N$,
> then $\bigvee_i u_i\in I$.

All joins in this test are computed in $B$. Order the result by
reverse inclusion. In (1) we require that the following trace be an
order isomorphism onto that ordered set. Put $C_X$ for the Boolean
algebra of complemented regions, and $m(c)$ for the mark of $c$.

$$
 T(A)=\{m(c):c\in C_X,\ A\le c^c\},\qquad
 A_I=\bigwedge_{m(c)\in I}c^c .
$$

**Every prescribed ideal is realized**, even when (1) fails.
Pull it back along $m$. The result is closed under all genuine
disjoint covers. Indeed $b(A)$, the band of laws carried by $A$,
preserves arbitrary meets and finite joins, hence it takes
$a^c=\bigwedge c_i^c$ to $m(a)=\bigvee m(c_i)$. Genuine covers
supply all partial sums and each maps to the appropriate partial
join. The [countable refinement argument](COMPLEMENTED_RECONSTRUCTION.md#why-the-ideals-are-exactly-the-traces)
now gives $T(A_I)=I$. Thus the two issues are whether different
regions have different traces and whether all traces obey the rule.

### Separation

Probabilities distinguish opens when for any $x\ne y$ some
probability gives different values on them. This is equivalent to
injectivity of the observation map $x\mapsto b(O(x))$, of $m$,
and of $T$. One faithful finite law suffices.

Indeed if $b(A)=1$, all probability carriers lie in $A$. Two
opens identified by $A$ have the same probability under every law,
so separation forces $A=1$. Applying this to $c^c\vee d$ shows that
$m$ reflects order, and the complemented meet basis gives injectivity
of $T$. Conversely $T(c^c)=M_X\cap\downarrow m(c)$ even without
separation. Intersect any representative of a smaller mark with $c$.
Thus injectivity of $T$ implies injectivity of $m$, in particular on
the open regions.

### Partition gaps

Recall that a [partition sum](COMPLEMENTED_RECONSTRUCTION.md)
consists of disjoint $c_i$ with supremum $a$ in $C_X$ such that
every subfamily has a supremum there. Its gap is the region
$$
 R=a\wedge\bigwedge_i c_i^c .
$$
This region is rare, meaning that it contains no nonempty complemented
region. Otherwise one could remove that complemented region from $a$
and still have an upper bound. Its emptiness is equivalent to the
cover being genuine. But
$$
 b(R)=m(a)\wedge\left(\bigvee_i m(c_i)\right)^c .
$$
Thus $R$ carries no probability exactly when the full sum is preserved
in $B_X$. In that case **every partial sum** is preserved in $B_X$.
Indeed the image of a partial sum separates the chosen terms from the
remaining ones. Intersect it with the full join.

Assume separation. The sequences tested in the abstract construction
are now exactly the images of partition sums whose gaps carry no
probability. For the reverse direction, reflect disjointness and each
least upper bound along $m$. All traces satisfy the rule iff those
gaps are empty. For necessity apply the rule to the trace of the gap
itself. This proves (1) equivalent to (2).

When every finite law extends cocontinuously, $b$ preserves countable
joins. A supremum existing in $C_X$ is the ambient supremum because
$C_X$ is a meet basis. Thus **every** gap carries no probability,
so (2) then requires all partition sums to be genuine. This is the
condition called `PartitionSound`. It holds for countably based
presentations. It can fail on [regular, faithfully measured
logics](CROWDED_COUNTEREXAMPLE.md).

## Why the discrete space suffices

Uniqueness already forces separation. For $c\in C_X$ send the output
$0$ back to $c$, the output $1$ back to $c^c$, and all other outputs
back to zero. This defines a coframe map on the discrete lattice.
Equal marks give the same map on probabilities. Reading the inverse
image of $0$ recovers $c$ if the lift is unique.

For existence assume separation. To test partition gaps it suffices
to take $a=1$, by prepending $a^c$ to any example. Take a partition
sum of $1$ whose gap carries no probability. Then
$$
 S\longmapsto\bigvee_{i\in S}m(c_i)
$$
is a complete Boolean homomorphism from $\mathcal P(\mathbb N)$ into
$B_X$ with marked range. This powerset is also the discrete band
algebra. Its [action on laws](BAND_REPRESENTATION.md) passes the
three tests. A lift has to pull the $i$th singleton back to $c_i$ by
injectivity of $m$. The complements of the singletons have zero
meet. The same must therefore hold for the $c_i^c$, as required.

Finally (2) suffices for all $Y$. By [split lifting](MIXTURE_BANDS.md#maps)
obtain a complete Boolean homomorphism $h:B_Y\to B_X$ preserving marks.
There is a unique Boolean homomorphism $g:C_Y\to C_X$ satisfying
$m_X g=h m_Y$. Apply $g$ to a genuine disjoint cover. The image marks
have the correct join, and all partial joins are marked. The gap test
makes the image a genuine cover. Now use the [extension
theorem](COMPLEMENTED_RECONSTRUCTION.md#maps) and complete generation
of the band algebra by observations. This proves (4), which includes
(3) as a special case.

## Lean references

* [BandMarks](../LocaleLean/Integration/BandMarks.lean) gives
  `separates_iff_mark` and `unmark_respects_of_reflection`.
  [PartitionHom](../LocaleLean/Integration/PartitionHom.lean) and
  [BandPartitions](../LocaleLean/Integration/BandPartitions.lean)
  give `partial_image`, `reflects_iff` and `reflects_iff_top`.
* [DiscretePartitions](../LocaleLean/Integration/DiscretePartitions.lean)
  gives `reflects_iff_discrete` for existence under separation.
  [SeparationTest](../LocaleLean/Integration/SeparationTest.lean)
  gives `separated_of_unique`, `represents_discrete_iff` and
  `represents_of_discrete`.
* [EventIdeals](../LocaleLean/Integration/EventIdeals.lean) gives
  `Order.IsEventIdeal`, `trace_realized` and `Band.recover`.
  [MarkedReconstruction](../LocaleLean/Integration/MarkedReconstruction.lean)
  gives `separates_iff_trace`, `reconstruction_iff` and `reflects_iff_gaps`.
