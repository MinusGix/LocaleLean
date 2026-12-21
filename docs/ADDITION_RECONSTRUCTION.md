# Reconstructing an arbitrary σ-frame from addition of laws

Let $X$ be a σ-frame. Take **all** its σ-valuations, including zero
and laws of infinite mass. Erase the tests and their prices. Retain
only the set $D$ of laws and the operation $+$ of pointwise addition.

**The addition table recovers $X$, and tells us which tests vanish
under each law.** Even the addition table of just the idempotents
suffices to recover $X$. Marking the subset $P$ of probability laws
inside $D$ recovers all prices, including infinity, by an explicit
formula. These assertions require no reference law, fittedness, basis,
or existence of probabilities.

Compare the [probability-only reconstruction](MIXTURE_RECONSTRUCTION.md).
In that setting a faithful finite law suffices, the unit of mass is
built in, and an observable zero partition is supplied separately.

## The order test

Give two laws the same class if they have the same absorbers,

$$
 p\sim q \iff \forall r\in D,\quad (r+p=r\ \Longleftrightarrow\ r+q=r).
$$

Form $C_p=\{q:p\sim p+q\}$ and order the family of all such sets by
**reverse inclusion**. Keep the Lindelöf elements, meaning those $C$
for which every cover $C\le\bigvee S$ has a countable subcover.
This can be expressed without join symbols. Every upper bound of
$S$ lies above $C$, and we require the same to hold for some countable
subset of $S$. The result is $X$. The image of $x\in X$ is

$$
 Z_x=\{p:p(x)=0\}.
$$

No empty set has to be adjoined. Here even $Z_1$ contains the zero law.

To prove this, observe that $r+p=r$ iff $p$ vanishes wherever $r$ is
finite. In particular, take $r$ equal to zero below $x$ and infinity
elsewhere. This tests exactly $p(x)=0$. Hence $\sim$ is equality of
the zero σ-ideals $I_p=\{x:p(x)=0\}$. Every σ-ideal occurs, since the
law zero on that ideal and infinite elsewhere is a σ-valuation.
Consequently

$$
 C_p=\{q:I_p\subseteq I_q\},\qquad
 \{C_p:p\in D\}^{\rm rev}\ \cong\ \mathcal H_\sigma X ,
$$

where $\mathcal H_\sigma X$ is the frame of σ-ideals. Each principal
ideal has the countable subcover property by induction on membership
in a generated σ-ideal. Conversely every ideal is the join of its
principal subideals. If it has the property then countably many
suffice, and their generators have a join in $X$. This join generates
the ideal. The empty subcover gives the principal ideal of bottom.

The principal-element argument is part of the usual σ-ideal completion
picture. See [SigmaIdealFrame](../LocaleLean/SigmaIdealFrame.lean)
for the universal property and the comparison with
[Manuell](manuell_congruence_frames.pdf).

### Variants of the input

* The idempotents $p+p=p$ are precisely the zero–infinity laws. For
  this subalgebra take $\sim$ to be equality. Each zero σ-ideal occurs
  once. Addition corresponds to intersection of ideals.
* More generally any set of probes with all the zero σ-ideals as
  patterns and any operation $m$ satisfying
  $p\sim m(p,q)\iff I_p\subseteq I_q$ give the same order of tests.
* In particular one can take all laws **on regions**, with $\sim$
  agreement on which observable opens are zero. To realize an ideal
  $I$, charge zero on the lower closure of countable joins of the
  $O_x$ with $x\in I$, and infinity elsewhere. Its zero pattern on
  opens is exactly $I$ since $x\mapsto O_x$ preserves countable joins
  and reflects order. In this version the relation specifies which
  family is being observed. See also [labeled probes](NULL_AGREEMENT.md).

## Recovering numerical values

Let $P\subseteq D$ mark precisely the laws with total one. For
$n>0$, $m\ge0$ integers, the bound $p(x)\le m/n$ holds iff

$$
 p\in Z_x \quad\text{or}\quad
 \exists q\in P,\ z\in Z_x,\ r\in D,\qquad np+r=mq+z.
$$

Each side is computed by repeated addition starting at $r$ or $z$.
Evaluating the equation at $x$ proves necessity of the numerical
inequality. For the converse set $t=p(x)$. When $0<t<\infty$ split

$$
 a(y)=p(x\wedge y),\qquad b(y)=p(x\vee y)-p(x),\qquad p=a+b.
$$

Only the price of $x$ must be finite for this split. Set $q=a/t$,
$z=nb$ and $r=(m-nt)q$. The equation follows. Taking the infimum of
all certified rational bounds gives the price exactly, with the empty
infimum giving infinity. If there are no probabilities, restriction
and normalization show that every price is zero or infinity.

A mark for the unit of mass matters. For example, doubling every law
is an automorphism of addition with inverse halving. It preserves all
zero sets while changing every positive finite price. Naming one
law without its prices can still be insufficient. On two discrete
points the map $(a,b)\mapsto(2b,a/2)$ preserves addition and fixes
the probability $(2/3,1/3)$ while interchanging the test atoms.
These two examples are elementary paper deductions.

## A second characterization of evaluation

Say $p$ is *certain* of the test $Z$ if in every split $p=u+v$ with
$u\in Z$, $u$ is the additive identity. For a probability and $Z=Z_x$
this says exactly $p(x)=1$, by the preceding split. An additive
function $f:D\to[0,\infty]$ equals evaluation at $x$ iff

* for every idempotent $e$, $f(e)=0$ iff $e\in Z_x$,
* $f(p)=1$ for every $p\in P$ certain of $Z_x$.

The idempotent zero on $\downarrow x$ absorbs everything in $Z_x$.
Thus $f$ vanishes on $Z_x$. If $0<p(x)<\infty$, apply the split
above. Normalizing $a$ gives a certain probability $q$, so
$f(tq)=t$ by additivity, monotonicity along the ray and rational
comparison.

For the infinite case use the idempotent $e$ whose zero ideal
consists of the tests covered by countably many finite-price opens
for $p$. We have $p+e=p$. If $f(p)$ is finite then $f(e)=0$, so
$x$ has such a cover. By countable continuity $p(x)$ is the supremum
of $p(x\wedge u)$ over finite-price $u$. Each valuation restricted
to $u$ is a summand of $p$, so those prices are already bounded by
$f(p)$. Hence $p(x)=\infty$ forces $f(p)=\infty$. **No continuity
assumption on the candidate $f$ is used.**

## Maps

Given an additive map $K:D_X\to D_Y$, the following tests are necessary
and sufficient for a unique σ-frame homomorphism $g:Y\to X$ with
$Kp=p\circ g$.

1. Pull each recovered test $y$ back on **idempotents**. There must
   be a recovered test $g(y)$ such that $Ke\in Z_y$ iff
   $e\in Z_{g(y)}$ for every idempotent $e$.
2. This assignment preserves top and binary meets.
3. $K$ sends probabilities to probabilities and takes certainty of
   $g(y)$ to certainty of $y$.

The idempotents separate tests. Apply the evaluation characterization
to $p\mapsto Kp(y)$, obtaining the required formula. Bottom and
countable joins follow by the zero tests on idempotents, since vanishing
on a countable join means vanishing on every term. The conditions
refer only to the two addition tables and their marks. In particular
they work even for a σ-frame with no probabilities.

## Lean sources

* [LindelofIdeals](../LocaleLean/Integration/LindelofIdeals.lean)
  gives `SigmaIdeal.subcover_iff` and `recover`.
* [IdealProbes](../LocaleLean/Integration/IdealProbes.lean)
  gives `probe_ideal`, `NullMixtures.Full.ideals`, `Full.read` and `allRegions`.
* [AbsorptionLogic](../LocaleLean/Integration/AbsorptionLogic.lean)
  gives `binaryPatterns`, `allPatterns` and `fromAddition_zero`.
* [FiniteIncrement](../LocaleLean/Integration/FiniteIncrement.lean)
  and [AdditiveBounds](../LocaleLean/Integration/AdditiveBounds.lean)
  give `increment_add`, `bound_iff` and `price_fromAddition`.
* [AdditiveEvaluation](../LocaleLean/Integration/AdditiveEvaluation.lean)
  and [AdditiveMaps](../LocaleLean/Integration/AdditiveMaps.lean)
  give `certain_iff`, `Calibrated.identify` and `addMap_iff`.
