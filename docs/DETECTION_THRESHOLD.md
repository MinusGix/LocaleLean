# The sharp size bound for detection by nulls

Let $X$ be a fitted σ-frame, $L=\mathcal S(X)$ its lattice of regions and
$\mu$ an arbitrary σ-valuation. The price is ordinary outer mass.
Let $T(A)$ record the zero-price regions below $A$. Write $\mathcal N$
for the ordinary fair-coin null ideal, including arbitrary subsets of
null sets. Its cofinality is the least number of null sets needed so
that every null set is contained in one of them.

**Below $\operatorname{cof}(\mathcal N)$ basic opens** the following
test is exact on every interval $[0,A]$.

$$
\begin{aligned}
 T\text{ is injective on }[0,A]\quad\Longleftrightarrow\quad&
 A\le O_{\bigvee_n u_n}\text{ for some sequence with }\mu(u_n)<\infty\\
 &\text{and every atom below }A\text{ has price zero.}
\end{aligned}
$$

A basis means generation by at most countable joins, allowing the empty
join. A set of basic opens is sufficient if it is join dense and every
σ-ideal is principal. A faithful valuation implies the latter condition.
Here an atom is a **region atom**, equivalently a σ-frame point.

For $A=1$ the first condition is σ-finiteness. For **bijectivity**
onto the bounded-join ideals add the [intrinsic test (L)](NULL_CRITERION.md).
If any faithful valuation exists, (L) is automatic for every law on $X$.
Thus under that additional hypothesis this is also the exact test for
full reconstruction. The weight bound alone concerns separation.

The bound is sharp even for regular pointless logics with a faithful
probability. At exactly $\operatorname{cof}(\mathcal N)$ the Boolean
fair-coin measure algebra has just one null region. The failure is
entirely in separation. It passes (L). Even in this case the
[diagram of orders of exact coin exceptions](COIN_COPIES.md) recovers
all regions, the observable logic and the reference probability.

## An exact criterion without a size bound

Call a probability on a region $A$ a probability on its own σ-frame of
opens. [There is an intrinsic test](CONGRUENCE_LAWS.md). Equivalently a
continuous probability on $L^{\mathrm{op}}$ gives value zero to the
congruence of $A$.

The following four conditions on $X$ are equivalent.

1. **Each Boolean principal interval $[0,A]$ carrying a probability
   contains an atom.** More precisely, require that $A$ carry a
   probability and each element of $[0,A]$ have a complement in
   that interval. The conclusion is that there is an atom below $A$.
2. Every Boolean *sublocale* carrying a probability contains an atom.
   Here Booleanity is tested on its own σ-frame of opens.
3. For every probability giving zero to every atom, $T$ is injective
   on $L$.
4. For every σ-valuation and every $A$ the displayed local test holds.

Condition 1 refers only to $L$. In particular it transfers under
all region order isomorphisms. Booleanity in 1 and in 2 need not agree
for a given region. For example, the opens of a convergent sequence
with its limit point form a non-Boolean logic. Every region is
complemented. To see this, isolate the open discrete part and the
closed singleton of the limit, and use the product decomposition at
this complementary pair. This last illustration is a paper argument.

### Why detection alone forces a finite-price cover

Say that nulls detect below $A$ if each nonempty $B\le A$ contains a
nonempty null subregion. Equal traces of $B$ and zero make injectivity
imply detection. Conversely use fittedness to test any failed comparison
$B\nleq C$ by cutting $B$ with the closed complement of an open
neighbourhood of $C$. The resulting nonempty part contains a null
witness. The same argument shows that every part of $A$ is generated
by its own nulls.

Suppose nulls detect below $A$. Intersect $A\wedge F_u$ over the opens
$u$ of finite price. Any nonempty part in the intersection would contain
a nonempty null, hence would meet a finite-price open. This is
impossible. In any σ-sublocale order a meet equal to zero reduces to
a countable submeet. Apply this to select the $u_n$. Then $A$ misses
$F_{\bigvee_n u_n}$, as required. This proof uses neither (L) nor
fittedness. In particular **injectivity alone forces σ-finiteness** for
the whole lattice.

See [LocalDetection](../LocaleLean/Integration/LocalDetection.lean),
`DetectsBelow.finite_cover` and `NullDetects.sigmaFinite`.

### The obstruction for one law

For this paragraph assume the finite-price cover of $A$ exists. By
[finite reduction](NULL_CRITERION.md#first-localize-the-law) there is
a finite law with the same zeros below $A$. Then detection fails below
$A$ iff there is a nonempty Boolean sublocale $B\le A$ such that **every
nonempty part of $B$ has positive price**.

Indeed restrict the finite law to a nonempty part $D$ with no nonempty
null subpart. Prices of subregions agree with the ambient prices there.
The restricted law is faithful, since in particular it has no nonempty
complemented null. Its nulls cannot generate $D$. By the [closed
Boolean criterion](NULL_SELECTION.md#rarity-and-the-boolean-obstruction)
there is a nonempty closed Boolean part of $D$. Its image in $X$ is
still Boolean. Every part of it still has the strict positivity property.
Conversely such a $B$ directly witnesses failure. Notice also that
normalizing the restricted finite law on $B$ gives a faithful probability.

See [BooleanBarrier](../LocaleLean/Integration/BooleanBarrier.lean),
`NoNullPart.probability` and `detectsBelow_iff_boolean`.

### Why the four conditions are equivalent

The preceding witness gives $2\Rightarrow4$. An atom in $B$ has
positive price. Necessity in the local test follows from detection
and the finite-price argument. Condition 4 implies 3 immediately.

For $3\Rightarrow1$, suppose $A$ carries a probability, $[0,A]$ is
Boolean and $A$ has no atom. Push that probability to $X$. Its carrier
$R$ lies below $A$. Every atom misses $R$, and hence has price zero.
But $R$ is nonempty and has no nonempty null part. Indeed a null
$N\le R$ is [rare relative to $R$](NULL_SELECTION.md#rarity-and-the-boolean-obstruction).
Taking the complement of $N$ in $[0,A]$ would force that complement
to contain $R$, so $N=0$.

For $1\Rightarrow2$ push a probability on a Boolean sublocale to $X$.
Its carrier $R$ is still Boolean, and the induced law on $R$ is faithful.
The σ-ideals of its opens are principal, so every region of $R$ is closed
and complemented. Apply 1 to $R$.

See [BooleanIntervals](../LocaleLean/Integration/BooleanIntervals.lean)
and [UniformDetection](../LocaleLean/Integration/UniformDetection.lean),
`BooleanIntervalsHavePoints.map`, `iff_internal`, `trace_iff`,
`bijective_iff` and `iff_probabilities`.

## Calculating the threshold

### Proper opens of random fair coins

For the countably based random-coin logic $X_0$, let
$U=\{u\in X_0\mid u\ne1\}$ with inherited order. Then

$$
  \operatorname{cof}(U)
  =\operatorname{cof}(\mathcal N)
  =\operatorname{cof}(P_0)
  =\operatorname{cof}(Q_0).
$$

Here $P_0$ is the null order and $Q_0$ the exact null order. The last
two equalities are the [Tukey comparison](CLASSICAL_NULLS.md).
For the lower bound on $\operatorname{cof}(U)$, every null region
has a proper open neighbourhood. For a fixed proper open $u$, the
ordinary null sets whose orbit hulls lie under $O_u$ have a common
ordinary null bound. Apply this to each member of a cofinal subset
of $U$.

For the upper bound take any cofinal family of null regions. Choose a
proper open $v$ above each member, giving a list of opens of the same
or smaller cardinality. Fix a countable basis $(b_i)$.
Include in a new family every finite bit flip of

$$ b_i\Rightarrow v\qquad(b_i\nleq v). $$

Each such open is proper. Only countably many were added per member.
Given $u\ne1$, intersect the open regions of **all finite bit flips**
of $u$. This is null. Indeed the complement of an ordinary open
representing $u$ has positive measure and its finite-change saturation
is conull by the zero-one law. Now apply the exact $G_\delta$ price
formula. This intersection is below one chosen $O_v$. If every flipped
$u$ were dense on $F_v$, its nonempty least dense sublocale would be
below $O_v$. Hence for some flip $g$ and some basic $b_i\nleq v$,

$$ g(u)\wedge b_i\le v. $$

It follows that $u\le g(b_i\Rightarrow v)$, as needed. This uses the
order-theoretic density test on the closed region, without identifying
a countable meet of random opens with set intersection.

See [CoinProperOpens](../LocaleLean/Integration/CoinProperOpens.lean),
`flip_piece`, `flip_witness` and `proper_cofinality`.

### Why this counts basic opens of the Boolean hull

Suppose $j:X_0\to Y$ embeds the random σ-frame in a Boolean one.
For each nonzero basic $b$ of $Y$ take the greatest $u$ with
$j(u)\le b^c$. Such $u$ exists by principality of σ-ideals in $X_0$.
It is proper. These $u$ are cofinal among the proper opens, since
$j(v)^c$ is nonzero for any proper $v$.

For the actual Boolean hull of the fair coins this bound is attained.
Every nonzero event contains a nonzero complement of an observable
open, by the countable closed normal form. The complements of a
cofinal family of proper opens are therefore order dense, and generate
by countable joins. This is **order density**. The usual distance
given by the mass of symmetric difference has a countable dense set.

Finally any nonempty Boolean sublocale supporting a faithful probability
and having no atoms contains a measured copy of $X_0$ in its observable
σ-frame. This is the [coin copy theorem](COIN_COPIES.md).
A σ-basis descends through every quotient. Thus an obstruction in
condition 1 forces at least $\operatorname{cof}(\mathcal N)$
basic opens in the original logic. Indeed the proof of $3\Rightarrow1$
gives a nonempty region with no null subpart, and the local argument
produces just such a Boolean sublocale.

See [CoinBooleanWeight](../LocaleLean/Integration/CoinBooleanWeight.lean),
[BooleanAtomThreshold](../LocaleLean/Integration/BooleanAtomThreshold.lean)
and [DetectionThreshold](../LocaleLean/Integration/DetectionThreshold.lean),
`BooleanCoin.weight`, `boolean_pointless_iff`, `WeightLE.intervals`,
`WeightLE.detection`, `WeightLE.recovery` and `pointless_failure_iff`.

The comparison is in classical set theory. No particular value of
$\operatorname{cof}(\mathcal N)$ beyond the ZFC bounds is assumed.
The cardinal and measure-algebra terminology is standard. The proof
here is internal to this development and makes no priority claim.
For the separate issue of reconstructing from the complemented
order alone see [partition thresholds](PARTITION_THRESHOLDS.md).
