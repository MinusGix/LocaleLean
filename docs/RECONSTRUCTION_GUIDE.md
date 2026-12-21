# What probability zero remembers

For random fair coins **one symmetric relation on certain zero regions
determines the original logic of observations**. Use the Boolean
sublocales. Two vertices are related if their join is Boolean.
[Reverse inclusion of neighborhoods](BOOLEAN_RECONSTRUCTION.md) gives
the sublocale order on these vertices. A second comparison gives the
observable opens. Every vertex has zero price and contains no nonempty
exact exception.

The **order of the exactly isolable null exceptions**
already determines every region, including those with positive probability.
So does a second order of the same size whose only common member with
the first is the empty region.
The resulting lattice determines the finite laws as a class. It leaves
a choice of observable opens, even after one specifies the entire fair
price function. Either a suitably chosen second price or the
action of the bilateral shift resolves that ambiguity.

Use $X$ for the σ-frame of observable opens, $L=\mathcal S(X)$ for the
lattice of σ-sublocales in inclusion order, $P$ for the zero regions of
the ordinary outer price and $Q$ for the elements of $P$ expressible as
countable meets of open regions. The words *piece* and *region* refer
to sublocales. Both orders include the empty sublocale.

## Ways to start with nulls

$$
 Q\quad\xrightarrow{\ \text{countably complete filters}\ }\quad
 P\quad\xrightarrow{\ \text{bounded-join ideals}\ }\quad L .
$$

* [The reconstruction proof](NULL_RECONSTRUCTION.md) gives the precise
  positive answer to the bounded-join conjecture. It explains the role
  of the smallest dense sublocale of each closed part and the danger
  in distributing intersections over arbitrary joins.
* [Exact exceptions](EXACT_RECONSTRUCTION.md) suffice even though a
  dense nonempty null region can contain **no** nonempty exact exception.
  One such region contains $2^{\mathfrak c}$ dense pieces with pairwise
  nonisomorphic internal sublocale lattices, where $\mathfrak c$ is
  the continuum.
* [Ordinary streams](CLASSICAL_NULLS.md) present $Q$ as the ordinary
  null $G_\delta$ sets modulo subsets of countable unions of closed null
  sets. The sizes are $|Q|=\mathfrak c$ and $|P|=2^{\mathfrak c}$.
* [Pieces with no exact subpart](NO_EXACT_PARTS.md) give two other
  reconstructions. Use all such pieces, or just those for which every
  cover by regions admits a countable subcover. The latter have size
  $\mathfrak c$. This is also the smallest number of monotone readings
  in chains that can distinguish the order of all regions.
* [Dense exact exceptions](DENSE_RECONSTRUCTION.md) by themselves
  recover the full lattice **and** the smallest dense sublocale $D$.
  First use filters and bounded joins to get $[D,\top]$. Recover
  all regions by completing its complemented order. Every symmetry
  extends uniquely to an ambient symmetry fixing $D$.
* [Matching dense exact nulls](NULL_MATCHING.md) records the checked
  interpolation and selection results and the remaining orbit question.
* [Overlaps of carriers](BOUNDARY_RECONSTRUCTION.md) explain why the
  second pair of orders suffices. The two restrictions of the fair law
  to any event and its complement have carriers whose intersection has
  no nonempty exact subpart. The cuts by these intersections generate
  every region.

## Zero increments inside an interval

Every interval $[A,B]$ on the coin is determined by the order of
its [regions of the same price as $A$](RELATIVE_NULLS.md), even
just those cut out in $B$ by countably many open tests. Conversely,
the interval order singles out exactly these two families.

* [When is the interval a region lattice?](INTERVALS.md) The bottom
  must admit countable witnesses for meets equal to it. On any
  σ-frame this suffices. On the coin a further regularity condition
  on $B\setminus A$ decides whether a nontrivial interval is a copy
  of the full lattice, with normalized prices.
* [Which laws survive?](QUOTIENT_LAWS.md) For any presented interval
  the finite observable laws are the original laws with full Boolean
  price on $B$ and zero Boolean price on $A$. An arbitrary interval
  need not have a presentation. For a fitted base carrying a faithful
  finite law all finite laws directly on the interval are still
  determined by the original laws carried on $B\setminus A$.
* [Small complemented cuts](LOCAL_CUTS.md) recover every interval
  of a countably based σ-frame, using partition sums in their
  abstract order. They need not include the interval's top.
* [How many tests?](TEST_SPECTRUM.md) On any fitted σ-frame,
  $Q(A)$ determines the number of opens needed to specify a null
  $A$, with a countable floor. [Products inside every exact null](NULL_PRODUCTS.md)
  realize all infinite sizes up to the continuum on the coin.

## What does one zero region remember?

Take a countable intersection $Y$ of regular regions, such as
the overlap of two event carriers. Write $Q(T)$ for the exact null
supersets of a null $T$.

* The [internal order of rare parts](INTERNAL_RARITY.md) determines
  $[0,Y]$ on the coin. For rare $Y$ the [branching proof](RARE_BRANCHING.md)
  needs no law. Its closed cuts yield products even though
  intersection does not generally distribute over their join.
* Excluding pieces containing such intersections in successively
  larger numbers of factors gives a [strict hierarchy](OVERLAP_HIERARCHY.md).
  All the resulting orders recover $L$. Even below the last one
  there are [$2^{2^{\mathfrak c}}$ nonisomorphic lower σ-ideals](LOWER_PRESENTATIONS.md)
  giving this reconstruction.
* [Every incoming isomorphism](UPPER_EXTENSIONS.md) of orders of
  exact null supersets extends uniquely to a coframe map precisely
  when the receiving base contains no whole nonempty boundary.
  For [boundary twins](BOUNDARY_TWINS.md), even matching both the
  lower and upper intervals with all prices can leave this extension
  possible in only one direction.
* A [marking](UPPER_MARKINGS.md) records which complemented
  decisions came from the original lattice. The possible markings
  and admissible prices can be chosen independently when the base
  may vary. [Finite and countable generation](MARKING_ORDER.md)
  give sharp restrictions on the order of choices. Within each
  nonempty whole boundary one finds
  [$2^{\mathfrak c}$ mutually nonisomorphic orders $Q(T)$](MANY_UPPER_INTERVALS.md)
  with no maximal marking.

## How much structure can one recover?

* **A single specified automorphism of $Q$** recovers the actual
  observable opens and the reference price on every region. Use the
  [bilateral shift](SHIFT_RECONSTRUCTION.md). Two symmetries give
  pointwise rigidity and force equality of all invariant regular
  presentations, with no size restriction. Shift invariance alone
  forces equality for regular presentations of
  [weight below $\operatorname{cov}(\mathcal M)$](CATEGORY_SELECTION.md).
* **Every coframe map is a [pasting of locale maps on a countable
  disjoint closed partition](PIECEWISE_MAPS.md)** for a countably
  based regular domain with a faithful finite law and any regular
  target. When both bases are countable, an isomorphism matches
  pieces by logic isomorphisms. [Simultaneous continuity](LOCAL_CONTINUITY.md)
  handles arbitrarily many target opens at once. For maps intertwining
  nonzero shift powers, one piece suffices and all fair prices agree.
  The [ordinary stream test](STREAM_SYMMETRIES.md#continuity-on-closed-pieces)
  uses closed pieces of a conull $G_\delta$ and inverse images of
  closed null sets.
* **The sharp basis bound for detection by nulls** is
  [$\operatorname{cof}(\mathcal N)$](DETECTION_THRESHOLD.md).
  Below it, detection on an interval means coverage by countably
  many finite-price opens and vanishing price of all its atoms.
  At the bound the Boolean measure algebra has only one null piece.
* **Even a trivial global null order admits a useful refinement.**
  Every regular pointless logic with a faithful probability is a
  [countably directed union of measured copies of the coin](COIN_COPIES.md).
  Retain the inclusion preorder of all copies and the transition
  actions on $Q$. [Eventual comparison and an inverse limit](DIRECTED_UNIONS.md)
  give all nulls and all regions. The full diagram also determines
  the opens and the reference law via [the symmetries at its
  nodes](MOTION_RECONSTRUCTION.md). The [diagram test](DIAGRAM_RECOGNITION.md)
  gives exactly which diagrams arise.
* **A classification by actions of one monoid.** Use the order $Q$
  with one shift to form a monoid $M$. Take nonempty right actions with
  injective orbit maps in which every countable family lies in one
  orbit. These give [all such logics and all their measured
  maps](COPY_ACTIONS.md). A map is just an equivariant function.

## Recovering observations

| Question | Result for the coin lattice |
|---|---|
| [Which nulls select the opens?](BOOLEAN_RECONSTRUCTION.md) | Mark the Boolean nulls. Their abstract order recovers the σ-frame, and their positions recover the actual observed family. |
| [Which subsets can be the opens?](ALL_LOGICS.md) | An intrinsic recognition test covers arbitrary σ-frames, including nonfitted ones. |
| [Which are copies of the original logic?](OBSERVABLE_RECOGNITION.md) | A test on an unlabeled family describes the orbit under all order symmetries. Preserving the fair prices gives the same orbit. |
| [When is the abstract logic forced?](COIN_LOGIC.md) | Exactly for countably based regular presentations. A countably based fitted nonregular example has all the same prices. |
| [What happens without a basis?](REGULAR_PRESENTATIONS.md) | $2^{\mathfrak c}$ pairwise nonisomorphic regular logics present the same measured lattice. |
| [Can price and null recovery separate?](LAYERS.md) | Two-layer examples distinguish fittedness, recovery of every price, recovery of nullity and abstract isomorphism of the null orders. |
| [How many named nulls select the logic?](CLASSICAL_NULLS.md#covers-determining-marks-and-cofinality) | The least possible number is $\operatorname{add}(\mathcal N)$, the additivity of the ordinary null ideal. A cofinal family can still fail. |
| [How many price functions select it?](PRICE_RECONSTRUCTION.md) | One always leaves continuum many images. Two recover the opens by a formula on complemented regions if the likelihood ratio is continuous and injective in the intended stream coordinates. |

The likelihood hypothesis matters. Merely asking for compatibility with both
laws can leave other presentations. The second price can be made
arbitrarily close to the first, uniformly in relative prices.

There is also a way of specifying the opens using **only agreement
about zeros**. Group region probabilities together when they give
zero to the same observable opens. A complemented region is observable
iff its nullity is constant on each class. This works for all
presentations of the coin lattice, with no regularity or basis
restriction. [The precise test](NULL_AGREEMENT.md) also treats
noncomplemented regions and logics without probabilities.
[Exactly continuum many questions](AGREEMENT_COUNTS.md) suffice and
are necessary in the worst case, even if an answer returns an entire
class of laws.

There is also a reconstruction with no nulls given. For a countably
based logic the Boolean order of the **complemented regions** alone
[determines the full lattice](COMPLEMENTED_RECONSTRUCTION.md).
A disjoint countable supremum must pass a test on **all subfamilies**.
Keeping every existing Boolean supremum loses information.
The [crowded example](CROWDED_COUNTEREXAMPLE.md) gives two regular
logics with identical probabilities on all complemented regions and
nonisomorphic full lattices. For atomic region lattices the
[least basis size allowing this order ambiguity](PARTITION_THRESHOLDS.md)
is the ultrafilter number $\mathfrak u$. The lower bound without
atomicity is the reaping number $\mathfrak r$.

## What if the laws themselves are unlabeled?

The input in each row is an abstract set with the indicated structure.
The underlying tests and their prices have been erased.

| Data | Recovered structure |
|---|---|
| [All probabilities with just fair mixing](MIXTURE_BANDS.md) | Absolute continuity, singularity, a complete Boolean algebra of events and all their prices. Its [normal finite laws](BAND_REPRESENTATION.md) represent all original finite laws. |
| [Mark the certainty faces of complemented regions](MARKED_FACES.md) | The region lattice and its coframe maps exactly under a [single discrete test](DISCRETE_TEST.md). A fair-law-preserving involution can move a marked face outside this family. |
| [All probabilities with fair mixing and agreement on observable zeros](MIXTURE_RECONSTRUCTION.md) | If a faithful finite law exists, the σ-frame and every numerical price. [Three tests](PROBABILITY_MAPS.md) identify maps. |
| [Addition of all σ-valuations](ADDITION_RECONSTRUCTION.md) | Any σ-frame and the zero tests of every law. Even the idempotents suffice to recover the σ-frame. Marking the probabilities gives every price. |
| [Addition with a family of priced finite laws](REFERENCE_CALIBRATION.md) | Every price iff no nonzero finite law is singular to every reference. One reference suffices for the coin. |

The last criterion uses a [Lebesgue decomposition and positive series
theorem](LEBESGUE_DECOMPOSITION.md) valid on every σ-frame, even when
the finite laws fail to extend to regions. If one reference is
insufficient and there are nonzero finite laws, the minimum number
is the greatest size of a pairwise singular family of nonzero finite laws.

## Symmetries and maps

[Maps of exact exceptions](NULL_MAPS.md) has a four-condition test for
extension to a coframe map, meaning preservation of arbitrary meets
and finite joins. Every symmetry extends uniquely. Given the observable
family, its preservation in the forward direction selects the pullbacks
of locale maps. For a locale isomorphism both directions are essential,
even if all prices are preserved.

[The stream classification](STREAM_SYMMETRIES.md) describes these maps
by Borel representatives, the role of conull $G_\delta$ domains, and
the correspondence between finite laws and ordinary finite Borel measures
absolutely continuous with respect to the fair law.

## Which exceptions disappear?

The [four conditions on survivors](SURVIVAL.md#the-test) characterize
the possible sets of exact exceptions remaining nonempty under a
change of observations. Such a set fixes every comparison between
inverse images of nulls. If no positive region disappears it fixes
the comparison on **all** regions. Each pattern has a realization
preserving every old price, with no faithfulness requirement on the
new law. For a [regular target with a faithful law](DIAGRAM_RECOGNITION.md#survival-with-a-faithful-law)
one asks which tests persist at a node of a diagram on $Q$.
[Some patterns are impossible](FAITHFUL_OBSTRUCTION.md) in every
faithful target. For a specific family one may prescribe any set
of disappearances while keeping an anchor alive. With a faithful
target precisely the countable prescriptions of disappearance work.
Each such prescription can be realized on the coin itself.

[Exactly continuum many](DISAPPEARANCE_TESTS.md) disappearance queries
are needed to tell all null pieces apart. Even a procedure choosing
queries adaptively needs this many on one fixed dense null piece
containing no nonempty exact part.

## Dropping the basis hypothesis

For **any law on a fitted σ-frame**, form the bounded-join completion
$B$ of $P$. Test whether every family of ideals intersecting in just
the bottom piece has a countable subfamily with the same property.
Call this (L). Let $D=\bigvee_L P$.

* [Exact criterion](NULL_CRITERION.md). Test (L) is equivalent to
  recovery of $[0,D]$ by traces. It is also equivalent to $B$ being
  isomorphic to some σ-sublocale lattice. Full recovery further requires
  that the nulls detect every nonempty region. On a countably based fitted
  logic full recovery amounts to σ-finiteness and absence of positive
  sublocale atoms.
* [Selection and detection](NULL_SELECTION.md). A faithful law on the
  same logic supplies uniform selection. For a finite fitted law the
  precise obstruction to detection is a nonempty closed Boolean sublocale
  of the random quotient. Atomlessness alone is insufficient.
* [What goes wrong](NULL_COUNTEREXAMPLE.md). Two fitted probability
  spaces generated by their null parts have the same null order but
  different lattices. A single null order supports all three failures
  of bijectivity, and some of its symmetries have no extension.

## When a law on observations extends to regions

The ordinary outer price is the infimum over open supersets. The
Boolean price uses finite Boolean combinations of opens as supersets.
Their extension problems differ outside fitted logics.

[Continuous valuations on the congruence frame](CONGRUENCE_LAWS.md)
recover the additive ordered cone of finite observable laws from
the region order alone, with their totals. This holds on every
σ-frame. Extension back to the region order asks for a different
continuity condition.

1. [Ordinary outer price](BEYOND_FITTED.md). An exact small-overlap
   condition works for arbitrary σ-valuations. A weaker condition on
   equal-price differences suffices for (L) to remain exact.
2. [Boolean price](BOOLEAN_EXTENSION.md). The greatest sublaw carried
   on each region always exists for finite laws. Its total is the
   Boolean price. A [test on sequences of implications](BOOLEAN_EXTENSION.md#a-test-on-the-original-logic-alone)
   decides whether a cocontinuous extension exists. For faithful laws
   it decides existence of any extension. For any finite law given
   directly on regions, (L) remains exact for its zeros.
3. [Separating examples](EXTENSION_EXAMPLES.md). Changing one observable
   price can destroy existence without changing any ordinary null.
   A Dirac law can have extensions without a cocontinuous one, even two
   extensions with no common probability upper bound.
4. [Countable selection on complemented regions](COUNTABLE_EXTENSION.md)
   makes every finite extension unique. A finite law extends exactly
   when its Boolean price vanishes on all rare regions. One law
   generates the extendible class under absolute continuity. This
   selection hypothesis holds whenever a faithful finite law exists.

## Infinite prices and atomic regions

* [σ-finite laws](SIGMA_FINITE_EXTENSIONS.md) distinguish a finite-price
  cover by opens from one by arbitrary regions. The latter suffices for
  (L) to be exact for the zeros of a region law.
* [Possible prices](POSSIBLE_PRICES.md) gives four possibilities for
  one region on the coin lattice, in every presentation. The
  [joint parameterization](RESIDUAL_PRICES.md) describes the choices
  on all regions together when σ-ideals of opens are principal.
* [Atomic regions](ATOMIC_REGIONS.md) gives the precise restriction
  on weights when every region is a countable join of atoms. It
  includes every countably based chain. The [tail chain](TAIL_PRICES.md)
  exhibits a priced atom missed by a countable cover of finite-price
  regions.

## Reconstructing from the zeros of point laws

[Extreme probabilities](POINT_RECOVERY.md) are precisely the points.
The marked faces give a Hausdorff topology on them whose closed sets
are the point traces of regions. This identifies all regions exactly
in the atomic case. For arbitrary regions the analogous comparison
uses carriers of laws. Even **all** ordinary prices on complemented
regions, with fair mixing, can agree for
[$2^{\mathfrak c}$ different region lattices](FILTER_LOGICS.md).

* [One point](ONE_POINT_RECONSTRUCTION.md). On every σ-frame the
  abstract order of the Boolean zeros of one extreme probability
  determines the full lattice and its Boolean price. For fitted
  logics ordinary zeros suffice.
* [Multiple points](MISSING_ATOMS.md). The midpoint of two point laws
  already permits ambiguity. One ideal per missing atom restores
  the lattice for a finite family.
* [Countable subsets](COUNTABLE_PARTITIONS.md). When these form the
  zero order, the extra datum for a countable family of charged points
  is a partition up to moving countably many old points. All such
  assignments occur on Boolean σ-frames.

## Evidence and scope

The linked notes identify Lean modules and individual theorem names.
The proofs use classical reasoning and choice. The notes identify
where additional interpretations are paper arguments.
The literature comparisons concern the supplied versions of
[Simpson](mrs.pdf), [Manuell](manuell_congruence_frames.pdf),
[Madden](kframesm.pdf) and [Bernardes](p2517.pdf).
Simpson announces the countably based regular classification in
Example 6.5. His §7 suggests the Boolean extension problem. The
negative examples concern that proposed generalization. No priority
claim is intended.
