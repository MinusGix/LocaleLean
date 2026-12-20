# What fair mixing determines by itself

Take all probabilities $D$ on an arbitrary σ-frame $X$ and keep only
$m(p,q)=(p+q)/2$. Forget every label, including the equivalence
relation in [reconstruction of the opens](MIXTURE_RECONSTRUCTION.md).
From this input one can recover

* absolute continuity and mutual singularity,
* a complete Boolean algebra $B$ of events and **every** price on it,
* the maps induced by complete Boolean homomorphisms in the reverse
  direction.

No reference probability, fittedness or countable basis is required.
The [representation theorem](BAND_REPRESENTATION.md) identifies $D$
with all normal probabilities on $B$. For random coins, $B$ is the
classical measure algebra. Deciding which of its events come from
complemented regions needs [an additional marking](MARKED_FACES.md).

## From one split to absolute continuity

Write $q\preceq_n p$ if starting at $p$ one can reach $q$ in $n$
steps, each from $m(r,s)$ to $r$. Write $q\ll_m p$ if there are
sequences $q_i,r_i$ such that

$$
 r_0=q,\qquad r_i=m(q_i,r_{i+1}),\qquad
 \forall i\ \exists n,\ q_i\preceq_n p .
$$

These are exact tests. Write $\beta_p(A)$ for the
[Boolean price](BOOLEAN_EXTENSION.md) of a region, even if no
σ-valuation on regions extends $p$. Then

$$
 \begin{aligned}
 q\preceq_n p
 &\iff \forall A,\quad \beta_q(A)\le 2^n\beta_p(A),\\
 q\ll_m p
 &\iff \forall A,\quad \beta_p(A)=0\ \Longrightarrow\ \beta_q(A)=0.
 \end{aligned}
$$

For one step the necessary and sufficient condition is that $2p-q$
be a positive law, automatically of total one. To pass from $n+1$
to $n$, choose a probability between $2^{-n}q$ and $2p$ in the
sublaw order. This is possible by adding the appropriate fraction
of their difference to the smaller law. Use that probability as
the first child. The sublaw order agrees with comparison of all
Boolean prices.

For the second equivalence, the equations for $r_i$ have a unique
solution given $q_i$. Evaluation on any observation gives a geometric
series with weights $2^{-j-1}$ starting at index $i$. The same formula
holds on Boolean prices. This proves the forward implication.
For the converse the [positive approximation theorem](LEBESGUE_DECOMPOSITION.md)
gives a sublaw $\tau\le q$ bounded by a finite multiple of $p$ with
total greater than $1/2$. Normalize $\tau$ to get $q_0$. It is a
finite descendant of $p$, and $q_0\le 2q$. The probability $2q-q_0$
is again absolutely continuous with respect to $p$. Repeat.
Thus a **single** geometric series of finite descendants suffices.

## Faces and events

A countably closed face is a subset $W\subseteq D$ satisfying

1. $m(p,q)\in W$ iff both $p,q\in W$.
2. If $r_i=m(q_i,r_{i+1})$ for all $i$ and every $q_i\in W$, then
   $r_0\in W$.

The relation $q\ll_m p$ holds exactly when every such face containing
$p$ contains $q$. One implication follows from the expansion above.
For the other, use the faces $\{p:\beta_p(A)=0\}$.

Declare $p\perp q$ if no $r$ has $r\ll_m p$ and $r\ll_m q$.
This agrees with absence of a common nonzero sublaw. One direction
uses normalization, the other uses singularity under absolute
continuity. Write $S^\perp$ for all probabilities singular to every
member of $S$. Then

$$
 S^{\perp\perp}
 =\left\{q:\exists (p_i)\in S^{\mathbb N},\
 q\ll_m \sum_{i\ge0}2^{-i-1}p_i\right\}.
$$

Indeed the [band decomposition](LEBESGUE_DECOMPOSITION.md) gives
a countable subfamily generating a band containing any specified
member. A geometric mixture has precisely the common zeros of that
subfamily. Conversely singularity to all its members implies
singularity to the mixture. This argument includes $S=\varnothing$.

Consequently $S^{\perp\perp}$ is the least countably closed face
containing $S$. The fixed points form $B$, ordered by inclusion.
Meets are intersections, arbitrary joins are double orthogonals of
unions, and complement is $W\mapsto W^\perp$. The Boolean laws
follow from the decomposition of finite laws into their band
components. If a control law exists, every nonempty face is
$\{q:q\ll_m p\}$ for some single $p$ in it.

## The prices

The price $p(W)$ is the greatest possible $f(p)$ among maps
$f:D\to[0,1]$ respecting midpoints and vanishing on $W^\perp$.
Equivalently, use the [finite certificates](MIXTURE_RECONSTRUCTION.md#how-to-read-a-numerical-price)
with zero set $W^\perp$. At depth $n$ all certificates bound the
price from above, and one lies less than $2^{-n}$ above it.

Here one uses a substantive fact about the representation on $B$.
Every decomposition of a represented probability on $B$ into two
equally weighted probabilities lifts to such a decomposition in $D$.
Both children are bounded by twice the normal parent, hence normal,
and the representation includes all normal probabilities.

For each region $A$ the face of laws carried by $A$ has orthogonal
$\{q:\beta_q(A)=0\}$. Hence **one unlabelled subset of probabilities**
specified as the zero set of a particular Boolean price suffices to
recover that entire numerical function. Distinct regions can have
identical functions.

## Maps

Let $F:D_X\to D_Y$ preserve midpoints. The following are equivalent.

* $F$ lifts fair splits. If $F(p)=m(q,r)$ then $p=m(s,t)$ for some
  $s,t$ with $F(s)=q$ and $F(t)=r$.
* $F^{-1}(W^\perp)=(F^{-1}W)^\perp$ for every countably closed face
  $W$ of $D_Y$.
* There is a unique complete Boolean homomorphism $h:B_Y\to B_X$
  with $F(p)(W)=p(h(W))$ for all $p,W$.

In the second condition it suffices to test the certainty faces of
observable opens. Indeed inverse image preserves arbitrary intersections
and bottom. For the faces on which it respects complement, it also
respects complement on their join, by De Morgan's law and monotonicity.
The observations [generate the entire algebra](BAND_REPRESENTATION.md).
The greatest-score formula bounds $F(p)(W)$ above by $p(F^{-1}W)$
under the complement condition. Apply it on the opposite side to
force equality. Conversely pulling a normal law back along a complete
Boolean homomorphism gives a normal law and lifts fair splits. The
latter uses the splitting theorem for maps of σ-frames.
The recovered $h$ acts by inverse image of faces.

In particular **midpoint bijections correspond exactly to Boolean
order isomorphisms in the reverse direction**. A bijection preserving
midpoints automatically lifts their decompositions.

## Lean references

* [MidpointPath](../LocaleLean/Integration/MidpointPath.lean) and
  [MixtureContinuity](../LocaleLean/Integration/MixtureContinuity.lean)
  give `path_iff`, `ac_iff_expansion`, `ac_iff_dominated` and `map_ac`.
* [CountableFaces](../LocaleLean/Integration/CountableFaces.lean),
  [MixtureBands](../LocaleLean/Integration/MixtureBands.lean) and
  [FaceRepresentation](../LocaleLean/Integration/FaceRepresentation.lean)
  give `series_unique`, `apart_iff`, `band_iff_series`, `face_iff_orth`,
  `face_hull`, `faceIso` and `principal_face`.
* [BandPrices](../LocaleLean/Integration/BandPrices.lean) gives
  `value_band`, `approx_band`, `mass_region` and `value_zero_face`.
* [FacePullback](../LocaleLean/Integration/FacePullback.lean),
  [BandMorphisms](../LocaleLean/Integration/BandMorphisms.lean),
  [MixtureDeterminism](../LocaleLean/Integration/MixtureDeterminism.lean)
  and [BandSymmetry](../LocaleLean/Integration/BandSymmetry.lean)
  give `maps_iff`, `lifts_iff_orth`, `lifts_iff_obs`, `band_equiv` and
  `midpoint_equiv_iff`. These are statements about arbitrary σ-frames.
