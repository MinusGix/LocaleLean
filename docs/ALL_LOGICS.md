# All observable logics on the reconstructed lattice

Let $P$ be the ordered set of null pieces of the random fair-coin
locale. Form $L=\mathcal B(P)$ by [bounded joins](NULL_RECONSTRUCTION.md).
An **observable family** is the image of the open sublocales under an
order isomorphism $\mathcal S(Y)\simeq L$, for some σ-frame $Y$.
Neither regularity nor fittedness is assumed.

There is an order test on subsets $S\subseteq L$ that recognizes **all**
such families. Once a family passes, three further order tests tell
whether it recovers all prices, recovers nullity, and presents a fitted
logic. The distinctions are strict. In particular, even the abstract
isomorphism types of the region lattice and the null order together
can fail to tell whether the null regions generate top.

For the smaller class of interpretations of the original coin logic
see [observable recognition](OBSERVABLE_RECOGNITION.md). For the
size of the class of regular logics see [regular presentations](REGULAR_PRESENTATIONS.md).

## Recognition from a subset

Use the following conditions.

1. The bounds belong to $S$. It is closed under binary meets, binary
   joins and countable joins taken in $L$. Every element has a
   complement **in $L$**.
2. Every countable join of members $v_i$ of $S$ satisfies
   $$z\wedge\bigvee_i v_i=\bigvee_i(z\wedge v_i)\qquad(z\in L).$$
3. Put $a\sim_z b$ when $z\wedge a=z\wedge b$, for $a,b\in S$.
   If $\sim_x$ is contained in $\sim_y$, require $y\le x$.
4. For each $u\in S$ there exists $z\in L$ such that for all $a,b\in S$
   $$a\sim_z b \quad\Longleftrightarrow\quad
     \forall d\in S,\quad a\wedge d\le u\ \Longleftrightarrow\ b\wedge d\le u.$$
   This realizes the clear congruence for the principal ideal of $u$.

These conditions are necessary and sufficient. The logic is then $S$
with its inherited operations. Every labeling is determined up to a
σ-frame isomorphism. The argument applies to **any** lattice admitting
a presentation by a fitted σ-frame with a faithful finite law.
One such presentation suffices. None is an input to conditions 1–4.

This is `Observable.KernelFamily`, `kernel_family_iff` and
`CantorSpace.NullPieces.all_logics` in
[AllLogics.lean](../LocaleLean/Integration/AllLogics.lean).

## Why kernel comparisons suffice

There is a general labeled theorem requiring neither an ambient law nor
fittedness. Let $Y$ be a σ-frame, $L$ any complete lattice and $o:Y\to L$
a proposed labeling. Require preservation of the bounds and binary
meets, and the local join law in 2 with $o(\bigvee_i a_i)$ on the
left. Require each cut $z\mapsto z\wedge o(a)$ to preserve arbitrary
joins. Use 3 for the labels, and in 4 test **every σ-ideal** $J$,
replacing $\le u$ by membership in $J$.

For any $z$, equality of restrictions defines a σ-congruence $\Phi(z)$
on $Y$. The local join condition is the key to the countable step.
The comparison condition makes $\Phi$ an order embedding into the
sublocale order. Stability of each labeled cut shows
$\Phi(\bigvee_i z_i)=\bigvee_i\Phi(z_i)$, since any pair identified at
every $z_i$ is identified at their join.

Every σ-congruence $Z$ is a join in sublocale order of clear congruences
below it. To see this, for each $a$ take the σ-ideal
$J_a=\{b:a\equiv_Z a\vee b\}$. Its clear lies below $Z$. If every
one of these clears identifies $a,b$, then $b\in J_a$ and $a\in J_b$,
so $a\equiv_Z a\vee b\equiv_Z b$. Condition 4 now makes $\Phi$ onto.
Finally $\Phi(z)\le O_a$ iff $z\le o(a)$, which identifies the inverse
on the opens.

Conversely, for actual sublocales,
$a\equiv_Z b$ iff $Z\wedge O_a=Z\wedge O_b$. This recovers $\Phi$
from any isomorphism giving the prescribed labels and proves uniqueness.
The formal result is `Observable.kernel_presentation_iff` in
[KernelPresentation.lean](../LocaleLean/SigmaSublocale/KernelPresentation.lean).

The comparison with Manuell is quite direct. See [*Congruence frames
of frames and κ-frames*](manuell_congruence_frames.pdf), especially
Corollary 3.46 and Theorem 3.47 on congruential biframes, and his clear
generation results discussed in [null selection](NULL_SELECTION.md).
Here the input is an abstract order and proposed tests. No second
biframe part is supplied, and the image, kernel and local join
conditions are written in the sublocale order.

### Why principal ideals suffice here

A complemented cut in a coframe is a left adjoint, so stability is
automatic. Pull back any one faithful finite fitted presentation of
$L$. Its outer prices restricted to $S$ form a finite σ-valuation by
conditions 1 and 2. This valuation is faithful. For complemented
$A\le B$ of equal price, the difference $B\wedge A^c$ is complemented
and null, hence zero. Consequently every σ-ideal of $S$ is principal
by [faithful selection](NULL_SELECTION.md#a-faithful-law-supplies-both-reductions).
This proves the reduction in 4 without assuming a basis. It also shows
that transporting a faithful finite law by pricing the new observables
is always faithful, even on a nonfitted receiving logic.

## Further order tests

Write $H_S(z)=\bigwedge\{u\in S:z\le u\}$. A region is **rare** if
$z\vee y=1$ implies $y=1$ for all $y$. In the coin completion the rare
regions are the principal ideals, exactly the original null pieces.
Define the following test at $z$.

> Every complemented $c\le H_S(z)$ satisfies $c\le z$.

For any passing family $S$ all the following criteria are exact.

| Property of the proposed logic | Order condition |
|---|---|
| Fitted | $H_S(z)=z$ for all $z$ |
| Regular | Every member of $S$ is a countable join of elements complemented **in $S$** |
| Isomorphic to the original coin logic | Regular and countably based |
| Some law has the original outer prices on every region | The displayed test holds at every $z$ |
| Some law has precisely the original null regions | The displayed test holds at every rare $z$ |

The first two are `KernelFamily.fitted_iff` and `KernelFamily.regular_iff`.
The third uses the [measured isomorphism theorem](COIN_LOGIC.md).
The last two are `price_criterion` and `null_criterion` in
[ObservablePrices.lean](../LocaleLean/Integration/ObservablePrices.lean).
The [paired examples](LAYERS.md) separate fittedness, recovery of
prices and recovery of nullity.

### Why the price tests use no prices

Fix a reference faithful finite fitted presentation with outer price
$p$. Its restriction to the proposed tests is the only possible price
on those tests for exact recovery. The ordinary outer extension of
that restriction is

$$p_S^*(z)=p(H_S(z)).$$

The neighborhoods of $z$ form a nonempty filtered family, so this
is cocontinuity of $p$. For nested regions $A\le B$,
$p(A)=p(B)$ iff every complemented part of $B$ lies in $A$.
In one direction use an original open containing $A$ and cut its
closed complement against any complemented part of $B$. This gives
a complemented null region. In the other direction, the whole of
$B$ outside each such open contains no nonzero complemented region
and therefore has price zero. Take infima over the original opens.

This proves the price test. It also gives **simultaneous recovery
of all finite laws** on the reference logic. Every original null
part stays null under any finite law. The same cuts show that equality
of the nested prices persists under each such law. The arbitrary
finite laws in this statement need not be faithful.

At a rare $z$ the local test asks just that $H_S(z)$ be rare. Thus
pricing the proposed opens by restriction already works for nullity
whenever any law could work. For necessity, the outer price of $z$
under *any* candidate law equals its outer price of $H_S(z)$ because
the neighborhoods are the same.

The price condition is also equivalent to the [small-overlap
criterion](BEYOND_FITTED.md) on the restricted law. Even if the
condition fails, the original price function on $L$ is the unique
[extension](COUNTABLE_EXTENSION.md) of these open prices as a
σ-valuation. This extension is cocontinuous and can be computed
by **finite Boolean neighborhoods**.

## What changes when a second law is supplied?

[Two prices](PRICE_RECONSTRUCTION.md) give an explicit recovery formula
under a hypothesis on the likelihood ratio in the intended stream
coordinates. A family satisfying the order test for prices is compatible
with both laws, including their outer prices on every region. Compatibility
alone does not assert that the ratio has the required interpretation in
the new coordinates. This distinction applies even when the only symmetry
fixing both prices is the identity.

All theorem statements above are formalized with classical choice.
The literature comparison concerns the methods and makes no claim of priority.
