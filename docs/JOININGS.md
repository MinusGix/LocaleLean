# Two systems on one pointless product

Let $T$ preserve a probability measure $\mu$ on $X$, and let $S$ preserve $\nu$ on $Y$. How
can the two run side by side? A *joining* is a probability measure on $X\times Y$ that is
invariant under $T\times S$ and has marginals $\mu$ and $\nu$. The product $\mu\times\nu$ is
one. If it is the only one, the systems are called *disjoint* (Furstenberg, 1967).

The marginals have to be imposed. The product space usually has many other invariant laws.
For example, let $T$ shift a sequence of coin flips and let $S$ rotate the circle by an
irrational angle. Hold all coins at 0 and let the circle turn: this is an invariant law of
$T\times S$, and it is not a joining.

On random spaces the condition on the marginals is automatic.

**Theorem** (`joiningEquiv`). Let both systems be ergodic. Then the joinings are exactly the
invariant laws of total mass one on $\mathrm{Ran}(\mu)\times\mathrm{Ran}(\nu)$.

**Corollary** (`disjoint_iff_unique`). The systems are disjoint exactly when
$\mathrm{Ran}(\mu)\times\mathrm{Ran}(\nu)$ has only one invariant law.

So disjointness is a property of one space with one map: unique ergodicity. The law with all
coins at 0 is not there, because the space $\mathrm{Ran}(\mu)$ has no point 000….

Here $\times$ is the product of locales, the tensor product `⊗σ` of σ-frames. Everything in
this section holds for maps of fitted σ-frames that preserve finite valuations of equal mass
(mass one for the corollary). No points are used.

## Why it works

Let $\lambda$ be an invariant law on $\mathrm{Ran}(\mu)\times\mathrm{Ran}(\nu)$. Its first
marginal is an invariant law on $\mathrm{Ran}(\mu)$. Ergodicity says that $\mu$ is the only
one (next section), so the marginal is $\mu$. The same holds for $\nu$.

Conversely, let $\rho$ be a joining. Its random space maps to both $\mathrm{Ran}(\mu)$ and
$\mathrm{Ran}(\nu)$, because its marginals ignore what $\mu$ and $\nu$ ignore. The two maps
combine to a map into the product, and the law of $\rho$ moves along it (`exists_random`).
With sets of points there is no such space to put $\rho$ on. A set of full measure still
admits invariant laws that ignore $\mu$ on smaller sets, and the intersection of all sets of
full measure is usually empty.

The proof needs the product to be fitted. Products of fitted σ-frames are fitted
(`Tensor.isFitted`).

## Ergodic means uniquely ergodic

**Theorem** (`ergodic_iff_onlyLaw`, `onlyLaw_iff_random`). Let $T$ be a continuous map that
preserves a finite measure $\mu$ on a second countable regular space. Then $T$ is ergodic
exactly when $\mathrm{Ran}(\mu)$ has only one invariant law of the mass of $\mu$.

A law on $\mathrm{Ran}(\mu)$ is a valuation on opens, and the classical theorem on ergodic
measures needs a measure. This gap is closed by an extension theorem.

**Theorem** (`exists_measure`). On a second countable regular space every σ-valuation on the
opens is the restriction of a Borel measure.

No finiteness is assumed. The laws on $\mathrm{Ran}(\mu)$ then turn out to be the measures
absolutely continuous with respect to $\mu$ (`exists_absolutelyContinuous` is the half that is
used), and an ergodic measure is the only invariant one of its mass among these.

## Regions of the product

Let the systems be ergodic and disjoint.

* Their product is ergodic (`onlyLaw_prod`, `ergodic_prod_of_disjoint`).
* Every region of $\mathrm{Ran}(\mu)\times\mathrm{Ran}(\nu)$ that $T\times S$ sends into
  itself is null, or it contains the random part of the product law
  (`zero_one_of_disjoint`).

The second statement speaks about all sublocales, as in [the zero-one laws](ZERO_ONE.md).

The converse fails: an ergodic product is not enough for disjointness. A system with an event
of probability strictly between 0 and 1 is never disjoint from itself, because two copies can
run in step (`not_disjoint_self`). But two independent sequences of coin flips, shifted
together, are ergodic (`shift_square`). So the product of two random coin spaces has at least
two invariant laws, the independent one and the copied one.

## Rotations

For rotations the converse does hold.

**Theorem** (`disjoint_rotation_iff`). Let $T$ be ergodic for a probability measure $\mu$ and
let $R$ be an ergodic rotation of a second countable, locally compact abelian group with an
invariant probability measure $h$. Let $T$ be continuous on a second countable regular space. Then $T$ and $R$ are disjoint exactly when $T\times R$ is
ergodic for $\mu\times h$.

Proof. Let $\rho$ be a joining. Slide it along the group: let $\rho_t$ be its image under
$(x,y)\mapsto(x,t+y)$. Each $\rho_t$ is again a joining, and the average of all $\rho_t$ is
$\mu\times h$ (`map_slide`). For a set $A$ of slides the average over $A$ is invariant and
absolutely continuous with respect to $\mu\times h$. As this measure is ergodic, the average
over $A$ is $h(A)\cdot\mu\times h$. This holds for all $A$, so $\rho_t=\mu\times h$ for almost
every $t$. Take one such $t$ and slide back (`eq_prod_of_fst`).

To apply this to a joining on the pointless product, one has to know that it is a measure on
the ordinary product. The two products agree if one factor is locally compact.

**Theorem** (`spatial_bijective`). Let $X$ and $Y$ be second countable and let $Y$ be locally
compact. Then $\mathcal O(X)\otimes_\sigma\mathcal O(Y)\cong\mathcal O(X\times Y)$.

## Coins and a circle

The shift of independent samples has an ergodic product with every ergodic map
(`ergodic_tail_prod`). This is the zero-one law for a [chain](ZERO_ONE.md#uncountably-many-states)
that takes the same step whatever the sample says. Together with the last section:

**Theorem** (`shift_disjoint_rotation`, `coins_disjoint_circle`). A sequence of independent
samples is disjoint from every ergodic rotation. In particular the shift of fair coin flips is
disjoint from the rotation of the circle by an irrational angle.

| Product | Invariant laws of mass one |
|---|---|
| ordinary | more than one, unless the samples are constant (`ordinary_not_unique`) |
| of the random spaces | exactly one (`random_unique`) |

Every region of the second product that the two maps send into itself is null or contains the
random part of the product law (`random_zero_one`).

## Common factors

A *common factor* is a third system $W$ to which both systems map, so that the two laws on $W$
are equal. It can be read off the product as a region.

**From factors to regions.** The two maps to $W$ agree on a part of the product, the fibre
product (`fibre`). It is invariant (`fibre_invariant`).

**From regions to factors.** Let $Z$ be a region of the product. Take the pairs $(a,b)$, with
$a$ an open of the first space and $b$ an open of the second, such that $a$ in the first
coordinate and $b$ in the second are the same on $Z$. These pairs form a σ-frame (`Agreement`).
If $Z$ is invariant and carries a joining, it is a common factor (`commonFactor`). On random
spaces each member of the pair determines the other (`fst_injective`, `snd_injective`), so this
σ-frame sits inside both systems.

**Theorem** (`le_fibre_iff_exists`). $Z$ lies in the fibre product of $W$ exactly when $W$ is a
factor of the agreement of $Z$. So the agreement is the largest common factor visible on $Z$.

All this needs no points. What remains is to know that fibre products are not empty in the
sense that matters, and here measures come in.

**Theorem** (`exists_joining_on_fibre`). Let two homeomorphisms of Polish spaces preserve
probability measures. The fibre product of every common factor of the two random systems
carries a joining.

The common factor is any σ-frame with any map, not necessarily invertible.

**Corollary** (`common_factor_iff`). The random systems have a nontrivial common factor exactly
when for some joining an open $a$ of the first and an open $b$ of the second, of probability
strictly between 0 and 1, are almost surely the same event.

**Corollary** (`trivial_of_disjoint`). Disjoint systems have no nontrivial common factor. For
example, a sequence of fair coin flips at all integer times and an irrational rotation of the
circle have none (`coins_circle_trivial`).

The converse of the last corollary is false: Rudolph (1979) found systems that are not disjoint
and have no common factor. That is not formalized here. In the language of regions: a joining may
live on a part of the product on which no two events agree.

### The proof

Every point of $X$ has an itinerary: for each open of $W$ and each integer time, the answer
whether the point is then in that open. The itineraries of the two systems have the same law,
because finitely many questions at possibly negative times can be moved to positive times, where
$W$ answers them (`itinerary_law`). On itineraries the map is a shift, which is invertible even
if the map of $W$ is not. Now choose an itinerary, and over it a point of $X$ and a point of $Y$
independently (`relProd`). The invertible shift makes this law invariant
(`measurePreserving_relProd`).

### Which joinings come from a factor?

Disjointness is stronger than having no common factor, so some joinings do not come from one.
Here is a test. Let $\rho$ be a measure on $X\times Y$ with marginals $\mu$ and $\nu$. Start at
$x$. Choose $y$ by the law of the second coordinate given $x$, then $x'$ by the law of the first
coordinate given $y$, then $y'$ given $x'$. Call $\rho$ a *zigzag* measure if $y'$ has the same
law as $y$, for almost every $x$ (`IsZigzag`).

**Theorem** (`isZigzag_iff`). Let $X$ and $Y$ be standard Borel spaces. Then $\rho$ is a zigzag
measure exactly when it is the relatively independent product over two measurable maps
$X\to V\leftarrow Y$ with the same law.

**Theorem** (`measurable_factor_iff`). Two invertible systems have a nontrivial measurable common
factor exactly when they have a zigzag joining other than the product.

The factor is explicit. Its points are probability measures on $X$. The map from $Y$ sends $y$ to
the law of $x'$ given $y$, and the map from $X$ sends $x$ to the law of $x'$ given $x$. The point
of the proof is that the two agree for almost every pair (`agree`). For a set $A$ let
$v(x)=P(x'\in A\mid x)$ and $w(y)=P(x'\in A\mid y)$. If $\rho$ is a zigzag measure then
$\int v^2$, $\int w^2$ and $\int v\,w$ are the same number, so $\int (v-w)^2=0$.

For relations between sets the analogous condition is: if $(x,y)$, $(x',y)$ and $(x',y')$ are
related then so are $(x,y')$. It says exactly that the relation is a fibre product.

For regions of the pointless product the following is known.

* The fibre product of every common factor of the random systems carries a zigzag joining
  (`exists_zigzag_on_fibre`).
* Every fibre product satisfies the zigzag condition for regions (`fibre_zigzag`). No points are
  used: the condition compares four parts of the space of quadruples.
* A region $Z$ is a fibre product exactly when it contains every region with the same agreement
  (`isFibre_iff`).
* A region that contains $\mathrm{Ran}(\mu\times\nu)$ and is not the whole product is never a
  fibre product (`fibre_eq_top`).

### The topology matters

A factor map here sends opens of $W$ to opens of the random space, so it is continuous on the
random space. A common factor in the sense of measure theory is only measurable, and it may be
visible in no pair of opens. It still prevents disjointness if its map is invertible, by the
same construction. The theorem on zigzag joinings is about these measurable factors.

## What the points hide

There are three spaces here. The ordinary product has invariant laws with the wrong marginals.
The random part $\mathrm{Ran}(\mu\times\nu)$ has only laws that ignore what $\mu\times\nu$
ignores, so it misses the copied law of two coin sequences. The product
$\mathrm{Ran}(\mu)\times\mathrm{Ran}(\nu)$ lies between them, and for ergodic systems it has
exactly the joinings.

The theorem on rotations is classical in substance, and so are the ergodic products. The
correspondence with invariant laws, and with it the reading of disjointness as unique
ergodicity, needs the product of the random spaces.

## Questions

* Is every region with the zigzag condition a fibre product (`fibre_zigzag`)? For ordinary
  relations between sets it is. If the region carries a joining, does it carry a zigzag joining?
* A common factor with an invertible map comes from a joining even if the two systems are not
  invertible (`measurePreserving_relProd`). Does this hold for every common factor?
* The random parts of two joinings that satisfy the zero-one law meet exactly when their null
  opens agree (`ran_inf_ne_bot_iff`). For which systems do the random parts of different ergodic
  joinings never meet?
* For three systems, pairwise independent joinings need not be independent. The product of
  three random spaces contains all of them. What does the part look like that projects to the
  random part of each pair?

## Lean files

| File | Contents |
|---|---|
| [Joinings.lean](../LocaleLean/Integration/Joinings.lean) | Joinings, the correspondence, disjointness, the zero-one law |
| [ErgodicUnique.lean](../LocaleLean/Measure/ErgodicUnique.lean) | Ergodicity as uniqueness of the invariant law |
| [RotationJoining.lean](../LocaleLean/Measure/RotationJoining.lean) | Joinings with a rotation as measures, products with a shift |
| [RotationDisjoint.lean](../LocaleLean/Integration/RotationDisjoint.lean) | Disjointness from rotations, coins and a circle |
| [CommonFactor.lean](../LocaleLean/Integration/CommonFactor.lean) | Fibre products and agreements, without points |
| [RelativeProduct.lean](../LocaleLean/Measure/RelativeProduct.lean) | The relatively independent product of two measures |
| [Zigzag.lean](../LocaleLean/Measure/Zigzag.lean) | Zigzag measures are relatively independent products |
| [CommonFactorJoining.lean](../LocaleLean/Integration/CommonFactorJoining.lean) | Itineraries, a joining on every fibre product |
| [CoinFactor.lean](../LocaleLean/Integration/CoinFactor.lean) | Coins at all integer times and a rotation |
| [ValuationMeasure.lean](../LocaleLean/Measure/ValuationMeasure.lean) | Valuations on opens are Borel measures |
| [TensorFitted.lean](../LocaleLean/SigmaFrame/TensorFitted.lean) | Products of fitted σ-frames are fitted |
| [TensorSpatial.lean](../LocaleLean/SigmaFrame/TensorSpatial.lean) | When the pointless product is the ordinary one |
