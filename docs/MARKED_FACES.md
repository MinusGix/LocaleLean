# Which maps of probabilities come from maps of regions?

For a σ-frame $X$ write $D_X$ for the probabilities with fair
mixing, $L_X$ for the lattice of regions, and $B_X$ for the complete
Boolean algebra of [countably closed faces](MIXTURE_BANDS.md).
For each complemented region $C$, mark the face
$$
 W_C=\{p:\beta_p(C)=1\}=\{p:R_p\le C\},
$$
where $\beta_p$ is Boolean price and $R_p$ is the carrier. Equivalently
one can mark all zero faces of complemented regions, since
$W_{C^c}=W_C^\perp$. Keep **the family of subsets**, with no names
for its members. Call this family $M_X$.

If probabilities distinguish observable opens, $C\mapsto W_C$ is a
Boolean order embedding. One faithful finite law suffices, by
normalizing its restrictions to nonempty complemented regions. For a countably based $X$, the **inclusion
order of the marks alone** now reconstructs $L_X$ by the
[partition sums construction](COMPLEMENTED_RECONSTRUCTION.md).

## The map theorem

Assume the probabilities of $X$ distinguish opens and every nonempty
gap of a partition sum carries a probability. A countable basis
suffices for the second assumption by partition soundness. These
two assumptions are [necessary and sufficient](DISCRETE_TEST.md)
for the theorem with all $Y$, as detected already by discrete
$\mathbb N$. There are **no restrictions on $Y$**.

A function $F:D_X\to D_Y$ is induced by a unique coframe map
$G:L_Y\to L_X$ iff

1. $F$ preserves midpoints.
2. For every $W\in M_Y$, $F^{-1}W\in M_X$.
3. For every $W\in M_Y$, $F^{-1}(W^\perp)=(F^{-1}W)^\perp$.

A coframe map preserves arbitrary meets and finite joins. Its action
on laws is characterized by
$$
 \beta_{F(p)}(A)=\beta_p(G(A)) \qquad(A\in L_Y).
$$
The proof also gives the equivalent statement for complete Boolean
homomorphisms $h:B_Y\to B_X$. Exactly those sending $M_Y$ into
$M_X$ come from coframe maps. If a prescribed family of actual
observable opens must be preserved as well, see
[the test for σ-frame maps](PROBABILITY_MAPS.md).

### Proof

By the [split lifting criterion](MIXTURE_BANDS.md#maps), conditions 1
and 3 produce a complete Boolean homomorphism $h$, acting by inverse
image on faces. The marked faces include all the observation faces.
Conversely every coframe map acts on bands by a complete Boolean
homomorphism satisfying
$$
 h(b_Y(A))=b_X(G(A))
$$
where $b(A)$ is the band of laws carried by $A$. This follows from
the transport of Boolean prices and the lift of fair splits. In
particular marks pull back to marks since complements are preserved.

Suppose now that $h$ sends marks to marks. Separation in $X$
allows us to define the unique Boolean homomorphism $g$ on
complemented regions satisfying $W_{g(C)}=h(W_C)$. Let $C_i$ be
disjoint complemented regions genuinely covering $C$, meaning
$C^c=\bigwedge_i C_i^c$. The map $b_Y$ preserves meets, so
$W_C=\bigvee_i W_{C_i}$. Applying $h$ gives the corresponding
equality in $B_X$. By order reflection $g(C)$ is the supremum of
the images among complemented regions. For each subfamily the source
has a complemented separator, and its image is a separator in the
target. Intersecting that separator with the full supremum yields
the required subjoin. The equality of marks says the gap carries no
probability. Hence the gap is empty and the cover is genuine.

The [extension theorem](COMPLEMENTED_RECONSTRUCTION.md#maps) now
gives $G$ uniquely. Its induced map on bands agrees with $h$ on all
observations, hence throughout by [complete generation](BAND_REPRESENTATION.md).
This explains the asymmetric assumptions on the two logics.

## A symmetry fixing the fair law that fails to lift

On random coins, for **each** bit $i$ there is an involution of the
probabilities that preserves fair mixing and fixes the fair law,
but whose inverse image of the certainty face for bit $i$ is
unmarked. Thus **no coframe endomorphism**, even one allowed to
move every observable open, induces that involution.

To construct it, start with an unmarked event $V$ in the classical
measure algebra, identified with $B_X$. Such events exist. A
nonzero rare region, for example the smallest dense sublocale, gives
a disjoint sequence of complemented regions with a subfamily having
no supremum among complemented regions. Its join in $B_X$ must be
unmarked by order reflection. More generally given a faithful finite law and partition
soundness, every band is marked iff every region is complemented.
The [crowded example](CROWDED_COUNTEREXAMPLE.md) explains why
partition soundness matters. One direction uses this missing subjoin argument,
and the other uses complete generation and preservation of meets
by $b_X$.

Let $E$ be the bit event and $T$ the automorphism flipping that bit.
$T$ exchanges $E,E^c$ and preserves the fair law. At least one of
$V\wedge E$ and $V\wedge E^c$ is unmarked, since marks are closed
under binary joins. Interchange the roles of the halves if necessary
to get an unmarked $Q\le E$. Put
$$
 J=Q\vee TQ,\qquad H(U)=(TU\wedge J)\vee(U\wedge J^c).
$$
Since $TJ=J$, this is a fair-law-preserving Boolean involution.
But $E\wedge H(E^c)=Q$, so $H(E)$ cannot be marked. The corresponding
action on probabilities has the required property. The argument
distinguishes a symmetry of all probabilities from a symmetry of
regions even after the numerical reference has been fixed.

[Overlaps of carriers](BOUNDARY_RECONSTRUCTION.md) give another
description of the marks and a way to locate, in the region
lattice, the obstruction when a mark is missing.

## Lean references

* [BandMarks](../LocaleLean/Integration/BandMarks.lean) gives
  `mark_le`, `mark_cover` and `unmark_respects`.
  [CoframeBands](../LocaleLean/Integration/CoframeBands.lean)
  gives `bandMap_region`, `bandMap_comp`, `lift_marks_iff` and
  `lift_push_iff`.
* [MarkedFaces](../LocaleLean/Integration/MarkedFaces.lean) gives
  `markedIso`, `marked_zero`, `pulls_lifts` and
  `pulls_iff_transport_of_reflection`.
* [MissingMarks](../LocaleLean/Integration/MissingMarks.lean),
  [BandSwitch](../LocaleLean/Integration/BandSwitch.lean) and
  [CoinSwitch](../LocaleLean/Integration/CoinSwitch.lean) give
  `marks_iff`, `bad_switch` and
  `CantorSpace.ProbabilityAlgebra.nonlifting_involution`.
