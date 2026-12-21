# When does the sublocale lattice determine the coin logic?

Let $X$ be the σ-frame of opens of the random fair-coin locale,
$\mu$ its law and $L=\mathcal S(X)$ its lattice of sublocales. One can
start with $L$ itself, with [the null order](NULL_RECONSTRUCTION.md),
or even with [the order of exact exceptions](EXACT_RECONSTRUCTION.md).

There are two distinct questions. Can we identify **which** members
of $L$ are the opens? And must any alternative logic presenting $L$
be isomorphic to the original one?

* [Observable recognition](OBSERVABLE_RECOGNITION.md) characterizes all
  the families obtained from the original one by symmetries. There are
  continuum many, even with every outer mass supplied.
* Suppose $\mathcal S(Y)\simeq L$. Then $Y\simeq X$ **iff $Y$ is
  countably based and regular**. The given lattice isomorphism need
  not implement that logic isomorphism. Neither a law nor fittedness
  nor pointlessness is required as an extra hypothesis on $Y$.
* Countable basis, fittedness, pointlessness, a faithful probability
  law and even an isomorphism preserving every outer mass are together
  insufficient. A doubled logic below satisfies all of these and is
  nonregular.

These statements have Lean proofs. The key classification of regular
random locales is announced by [Alex Simpson, *Measure, Randomness
and Sublocales*](mrs.pdf), Example 6.5, p. 27. The supplied version
defers its proof to reference [20], listed there as *The locale of
random sequences*, in preparation. Below is the argument formalized
here, together with consequences for alternative presentations. We
make no claim of priority.

## Transport the law first

Suppose $g:\mathcal S(Y)\simeq\mathcal S(X)$ and both frames are
fitted. Then

$$
 \nu(v)=\mu^*(g(O_v)),\qquad \nu^*(A)=\mu^*(g(A)).
$$

Indeed the outer valuation is cocontinuous on the lattice, and the
open neighborhoods of $A$ form a filtered family with meet $A$.
The law has full random part iff its transport does, because the
random part is the least region of full mass. Thus faithfulness
transports. This is [LawTransport.lean](../LocaleLean/Measure/LawTransport.lean),
`along_outer`, `along_ran` and `along_faithful_iff`.

A lattice isomorphism also detects pointlessness. The
[atoms of the sublocale lattice](../LocaleLean/SigmaSublocale/PointAtoms.lean)
correspond to points of the σ-frame. A region of random coins cannot
have a point since it would induce a point of the whole.

## Regularity supplies clopens

Write $a\prec b$ if some $v$ has $a\wedge v=0$ and $b\vee v=1$.
Regularity here means that each $b$ is the countable join of opens
rather below it. This implies fittedness and interpolation.

For interpolation, first separate any binary cover $a\vee b=1$.
Choose $a_i\prec a$, $b_i\prec b$ joining to $a,b$ and witnesses
$p_i,q_i$, respectively. Put

$$
 c=\bigvee_i(a_i\wedge\bigwedge_{j\le i}q_j),\qquad
 d=\bigvee_i(b_i\wedge\bigwedge_{j\le i}p_j).
$$

Every term on one side misses every term on the other, by comparing
the indices. Also $c\vee b=a\vee d=1$. Apply this separation to
$b\vee v=1$ in the definition of $a\prec b$ to interpolate.
[Normal.lean](../LocaleLean/SigmaFrame/Normal.lean) proves this with
increasing approximants. For fittedness see
[RegularInterpolation.lean](../LocaleLean/SigmaFrame/RegularInterpolation.lean).

**If a faithful finite law exists, there is a clopen between $a$ and
$b$ whenever $a\prec b$.** Interpolate twice to get
$a\prec c\prec d\prec b$. One of $(a,c),(c,d)$ has mass gap no more
than half the original gap. In either case the new upper bound is
rather below the old one. Iteration gives nested $p_i\prec q_i$
with gap tending to zero and witnesses $v_i$ to $q_{i+1}\prec q_i$.

Take $U=\bigvee_i p_i$ and $V=\bigvee_i v_i$. They are disjoint
because $U\le q_{i+1}$ for each $i$. Since $q_i\vee v_i=1$,

$$
 \mu(1)-\mu(U\vee V)\le\mu(q_i)-\mu(p_i).
$$

Thus $U\vee V$ has full mass and equals top by faithfulness. The
clopen $U$ lies between $a,b$. Consequently regularity and generation
by countable joins of clopens coincide in this class. This argument
uses neither a countable basis nor pointlessness. See
[RegularLogic.lean](../LocaleLean/Integration/RegularLogic.lean),
`clopen_between` and `regular_iff_clopen`.

## Cutting a clopen at any prescribed mass

In a pointless clopen-generated σ-frame with a faithful finite law,
the following stronger divisibility statement holds. If $D$ is clopen
and $0\le t\le\mu(D)$, some clopen $C\le D$ has $\mu(C)=t$.
[ClopenCuts.lean](../LocaleLean/Integration/ClopenCuts.lean) proves
`cheap_cover` and `cut` without a countable basis.

For every $\epsilon>0$ the clopens of cost below $\epsilon$ have a
countable subfamily with the same join, by [faithful selection](NULL_SELECTION.md).
If this join is proper, its nonempty closed complement meets an open
of cost below $\epsilon$ by the small-part argument in the
[atom theorem](NULL_RECONSTRUCTION.md#mixed-spaces-and-positive-atoms).
Every clopen in a decomposition of that open was already covered,
a contradiction.

Starting with $0\le D$, maintain nested pairs $A\le B$ of clopens with
$\mu(A)\le t\le\mu(B)$. If the upper endpoint has price $t$, use it.
Otherwise start at $A$ and successively add the cheap clopens restricted
to $B$. Take the partial unions immediately before and after the first
crossing of $t$. This gives a new pair with gap below $\epsilon$.
Iterate with $\epsilon$ tending to zero. The join of the lower bounds
and the join of the complements of the upper bounds are disjoint and
together have full mass, hence are complementary. The lower join
therefore gives the desired clopen.

## Matching two logics

For two such spaces with countable bases and the same total mass,
refine each basis to a countable clopen basis. Build a list of pairs
of clopens. The invariant is equality of the prices of **each joint
pattern of yes and no answers** to the tests listed so far.

To add a requested clopen on the left, compute its mass within each
old cell. Cut the partner cell on the right at precisely that mass.
The finite union of these cuts is the new partner. Modularity gives
equality for the complementary answers too. Alternate sides and
exhaust both bases.

Declare two opens paired when they are countable joins of paired
tests. The relation covers both frames. Prices agree first for
finite unions and then for countable unions by continuity from below.
Pairing is closed under binary union. Now faithfulness gives

$$
 u\le w\quad\Longleftrightarrow\quad\mu(u\vee w)=\mu(w).
$$

Thus order comparisons agree on both sides, so pairing is single-valued
in both directions and defines a measure-preserving order isomorphism.
An order isomorphism of σ-frames preserves the σ-frame operations.

See [MatchingTests.lean](../LocaleLean/Integration/MatchingTests.lean),
`ClopenCuts.classification`. Applying this to the transported law proves
`CantorSpace.NullPieces.logic_iff` in [RegularLogic.lean](../LocaleLean/Integration/RegularLogic.lean).
Conversely a copy of $X$ inherits countable basis and regularity.

### Why giving every price leaves the same families

On $X$ all faithful probability laws lie in one orbit under logic
automorphisms. Given any lattice symmetry $g$, transport the original
price along it. Choose a logic automorphism $f$ converting the original
price to this transported one. Acting first by the lattice map induced
by $f$ and then by $g$ leaves all outer masses unchanged. It gives
exactly the same **set of opens** as $g$, since $f$ permutes the opens.
See [ObservableClassification.lean](../LocaleLean/Integration/ObservableClassification.lean),
`faithful_law_orbit`, `classification` and `same_families`.

## Which regions carry copies of the whole?

A region $Y$ passes the following test if every element of
$[\bot,Y]$ complemented **in that interval** and rare **in the whole
lattice** is bottom. Rarity means $A\vee B=\top\Rightarrow B=\top$
for every $B$. For a faithful fitted finite law it agrees with
[ambient nullity](NULL_SELECTION.md#rarity-and-the-boolean-obstruction).

On any such base the following three statements are equivalent.

1. $Y$ passes the test.
2. The restricted law on $Y$ is faithful.
3. Some faithful finite law exists on $Y$.

The internal outer mass agrees with ambient outer mass on the interval.
Faithfulness is equivalent to having no nonzero complemented null.
For the third implication push a proposed law on $Y$ to the base.
Every ambient null stays null under this finite law, by
[change of law](CHANGE_OF_LAW.md). Thus a nonempty relatively
complemented ambient null would contradict its faithfulness on $Y$.
See [FaithfulRegions.lean](../LocaleLean/Integration/FaithfulRegions.lean),
`onSublocale_faithful_iff` and `faithful_exists_iff`.

On random coins, if $Y\ne\bot$ passes the test, it has positive price.
Normalize its restriction. Countable basis, clopen generation and
pointlessness pass to this quotient. The classification now gives
a measured copy. Conversely an isomorphism of the interval with $L$
supplies a faithful probability law by transport. Thus

$$
 [\bot,Y]\simeq L\quad\Longleftrightarrow\quad
 \mathcal O(Y)\simeq X\quad\Longleftrightarrow\quad
 Y\ne\bot\ \text{and }Y\text{ passes the test}.
$$

Every complemented region passes, since its relatively complemented
parts are complemented globally. Each nontrivial complementary split
therefore gives $L\simeq L\times L$. See
[CoinRegions.lean](../LocaleLean/Integration/CoinRegions.lean),
`region_copy`, `interval_copy_iff`, `logic_copy_iff` and `two_copies`.

## Doubling a closed part

Take a proper dense open $u$ of $X$, for instance the [rare-block
alarm](SIGNED_GAMES.md). Consider the σ-frame

$$
 Y=\{(a,b)\in X^2:a\wedge u=b\wedge u\},\qquad
 \nu(a,b)=\tfrac12(\mu(a)+\mu(b)).
$$

It has coordinatewise operations and a faithful probability law.
If $c_i$ is a basis for $X$, the pairs $(c_i,c_i\wedge u)$ and
$(c_i\wedge u,c_i)$ are a basis for $Y$. The diagonal map $X\to Y$
rules out points.

Fittedness requires care. For $a\nleq b$ in $Y$, say $a_1\nleq b_1$,
produce $c,d$ with $a\vee c=1$, $d\nleq b$, $d\wedge c\le b$.
If $a_1\wedge u\nleq b_1$, take a clopen $p\le a_1\wedge u$ with
$p\nleq b_1$ and use the diagonals of $p^c,p$. Otherwise choose
$p\le a_1$ with $p\nleq b_1$ and use
$c=(u\vee p^c,1)$ and $d=(p,p\wedge u)$. This is the separation
criterion for fittedness under a faithful finite law.

Now $s=(1,u)$ cannot be a countable join of tests rather below it.
If $a\prec s$ with witness $c$, then $a_1\wedge c_1=0$ and
$u\vee c_2=1$. Agreement on $u$ gives $a_1\wedge c_2\wedge u=0$.
Density forces $a_1\wedge c_2=0$ and so $a_1\le u$. This rules out
a join with first coordinate $1$.

Yet $O_s$ and $F_s$ are both nonempty, and diagonal clopens generate
each quotient. Their restrictions are faithful and each is a copy
of random coins after normalization. Splitting gives
$\mathcal S(Y)\simeq L\times L\simeq L$. Transport $\nu$ to $X$ and
use the faithful-law orbit to arrange equality of **every** outer
mass. Both logics have full null reconstruction. They are inequivalent
even as unmeasured σ-frames because one is regular and the other is not.

The construction is in [Doubled.lean](../LocaleLean/Integration/Doubled.lean).
The resulting `not_isomorphic`, `generated`, `measured_lattice` and
`same_null_order` are in [DoubleCoin.lean](../LocaleLean/Integration/DoubleCoin.lean).
This example addresses unrestricted uniqueness. It does not contradict
Simpson's characterization within the regular class.
